import Persistence.Pairing
import Persistence.ShortLines

/-!
CCXXX Lemma 3.2. Short independent vectors stay independent in the
residue space. A matching between two such lists gives one basis
containing the primal lines and a dual basis containing the dual lines.
-/
noncomputable section
namespace Persistence.ShortLines
open Module Submodule Adaptation
open scoped TensorProduct RealInnerProductSpace
variable {ι κ : Type}

section Reduction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {δ : ℝ}

/-- The saturated section on a short integral vector is minimal at
this allowance, even if the representative is not primitive. -/
theorem short_minimal {x : E} (mem : x ∈ M) (nz : x ≠ 0) (le : ‖x‖ ≤ 2 ^ δ) :
    Minimal M δ (ℝ ∙ x) := by
  have full := (full_bot (M := M)).adjoin mem
  rw [bot_sup_eq] at full
  refine ⟨full,bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp nz),?_,?_⟩
  · have gram := (gram_lattice full (v := fun _ : Unit => x)
      (linearIndependent_unique_iff.mpr nz) (by simp) (fun _ => mem)).1
    rw [Matrix.det_unique,Matrix.gram_apply,real_inner_self_eq_norm_sq] at gram
    have vol_bound := (sq_le_sq₀ full.vol_pos.le (norm_nonneg _)).mp gram
    rw [dim,finrank_span_singleton nz,Nat.cast_one,mul_one,cost]
    simpa only [Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num)] using
      (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) full.vol_pos (by positivity)).mpr
        (vol_bound.trans le)
  · intro I _ pos lt
    have a := finrank_lt_finrank_of_lt pos
    have b := finrank_lt_finrank_of_lt lt
    rw [finrank_bot] at a
    rw [finrank_span_singleton nz] at b
    omega

variable {p : ℕ} [Fintype ι] {v : ι → M}

/-- Use the preimage of the span of the reductions. Its section on
the real span contains all the short vectors. Summing the one-line
Gram estimates gives cost below log₂ p, so this section has index one
by the prime index obstruction. Its reduction has the original rank. -/
theorem independent_mod (h : Normalized M) (hp : p.Prime) (pos : 0 ≤ δ)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (li : LinearIndependent ℝ (fun i => (v i : E))) (le : ∀ i, ‖(v i : E)‖ ≤ 2 ^ δ) :
    LinearIndependent (ZMod p) (fun i => reduce p (v i)) := by
  have : Fact p.Prime := ⟨hp⟩
  let W := span (ZMod p) (Set.range fun i => reduce p (v i))
  let U := span ℝ (Set.range fun i => (v i : E))
  let N := preimageGrade W
  have d : Between M N p := preimage_between hp W
  have : DiscreteTopology N := discrete_sub d.upper
  let F := fun i => ℝ ∙ (v i : E)
  have short (i) : Minimal N δ (F i) :=
    short_minimal ⟨v i,show reduce p (v i) ∈ W from subset_span (Set.mem_range_self i),rfl⟩
      (li.ne_zero i) (le i)
  have sum : join F Set.univ = U := by simp [U,span_range_eq_iSup,join,F]
  have full : Full N U := sum ▸ (minimal_join short Set.univ).1
  have cheap : cost N U ≤ δ * dim U := by rw [← sum]; exact minimal_join_cost short _
  have orig := d.full.mpr full
  have equal := (cheap_unchanged h d hp pos cut orig cheap).1
  have sub : (inside M U).baseChange (ZMod p) ≤ W :=
    (d.reduce_section.mpr equal).trans (preimage_residual hp W).le
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ι ≤ finrank (ZMod p) W
  rw [← finrank_span_eq_card li, ← reduction_rank orig hp]
  exact finrank_mono sub

end Reduction

section Matching

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {v : ι → V} {w : κ → Module.Dual K V}

omit [FiniteDimensional K V] in
/-- Extend an independent list without changing any of its vectors. -/
private theorem extend_list (li : LinearIndependent K v) :
    ∃ (τ : Type) (b : Basis τ K V), ∀ i, ∃ t, b t = v i := by
  let s := li.linearIndepOn_id
  exact ⟨_,Basis.extend s,fun i => ⟨⟨v i,s.subset_extend (Set.subset_univ _)
    (Set.mem_range_self i)⟩,Basis.extend_apply_self _ _⟩⟩

/-- Independently prescribe all values on a list of independent forms. -/
private theorem lift_axis [DecidableEq κ] (lw : LinearIndependent K w) (j : κ) :
    ∃ x : V, ∀ k, w k x = if k = j then 1 else 0 := by
  classical
  obtain ⟨τ,b,hb⟩ := extend_list lw
  choose t ht using hb
  have inj : Function.Injective t := by
    intro k l e
    exact lw.injective (by rw [← ht k,← ht l,e])
  obtain ⟨x,hx⟩ := (Module.evalEquiv K V).surjective (b.coord (t j))
  refine ⟨x, fun k => ?_⟩
  have q := LinearMap.congr_fun hx (b (t k))
  rw [Module.evalEquiv_apply,Module.Dual.eval_apply,Basis.coord_apply,
    Basis.repr_self,Finsupp.single_apply,ht] at q
  simpa only [inj.eq_iff] using q

/-- Lift the dual axes. When a form is paired, use the specified
primal line itself, rescaling to make the value exactly one. -/
private theorem matched_axis [DecidableEq κ] (lw : LinearIndependent K w)
    (row : ∀ j i k, w j (v i) ≠ 0 → w j (v k) ≠ 0 → i = k)
    (col : ∀ i j k, w j (v i) ≠ 0 → w k (v i) ≠ 0 → j = k) (j : κ) :
    ∃ x : V, (∀ k, w k x = if k = j then 1 else 0) ∧
      ∀ i, w j (v i) ≠ 0 → K ∙ v i = K ∙ x := by
  by_cases paired : ∃ i, w j (v i) ≠ 0
  · obtain ⟨i,hi⟩ := paired
    refine ⟨(w j (v i))⁻¹ • v i,?_,?_⟩
    · intro k
      rw [map_smul,smul_eq_mul]
      split
      next eq => rw [eq,inv_mul_cancel₀ hi]
      next ne => rw [show w k (v i) = 0 from of_not_not fun h => ne (col i k j h hi),mul_zero]
    · intro k hk
      rw [row j k i hk hi,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hi))]
  obtain ⟨x,hx⟩ := lift_axis lw j
  exact ⟨x,hx,fun i hi => (paired ⟨i,hi⟩).elim⟩

/-- A common basis adapted to arbitrary independent, partially matched
lists. The unpaired primal vectors are extended inside the common kernel.
Each input form itself is a member of the dual basis. -/
theorem match_basis [Fintype κ] (lv : LinearIndependent K v) (lw : LinearIndependent K w)
    (row : ∀ j i k, w j (v i) ≠ 0 → w j (v k) ≠ 0 → i = k)
    (col : ∀ i j k, w j (v i) ≠ 0 → w k (v i) ≠ 0 → j = k) :
    ∃ (τ : Type) (b : Basis τ K V),
      (∀ i, ∃ t, K ∙ v i = K ∙ b t) ∧ (∀ j, ∃ t, w j = b.coord t) := by
  classical
  let A : V →ₗ[K] (κ → K) := LinearMap.pi w
  let c := Pi.basisFun K κ
  choose x hx paired using matched_axis lw row col
  let s : (κ → K) →ₗ[K] V := c.constr K x
  have split : A.comp s = LinearMap.id := by
    apply c.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.id_apply,show s (c i) = x i from c.constr_basis K x i]
    funext j
    rw [show A (x i) j = w j (x i) from rfl,hx]
    unfold c
    rw [Pi.basisFun_apply,Pi.single_apply]
  have section_id (u) : A (s u) = u := LinearMap.congr_fun split u
  let T := s.coprod A.ker.subtype
  have first (y : (κ → K) × A.ker) : A (T y) = y.1 := by
    rw [LinearMap.coprod_apply,map_add,section_id,
      show A (A.ker.subtype y.2) = 0 from y.2.property,add_zero]
  have bij : Function.Bijective T := by
    constructor
    · intro y z eq
      have same : y.1 = z.1 := by rw [← first y,← first z,eq]
      rw [LinearMap.coprod_apply,LinearMap.coprod_apply,same] at eq
      exact Prod.ext same (Subtype.ext (add_left_cancel eq))
    · intro y
      have zero : y - s (A y) ∈ A.ker := by
        rw [LinearMap.mem_ker,map_sub,section_id,sub_self]
      exact ⟨(A y,⟨_,zero⟩),show s (A y) + (y - s (A y)) = y by abel⟩
  let e := LinearEquiv.ofBijective T bij
  let u := fun i : {i // v i ∈ A.ker} => (⟨v i.val,i.property⟩ : A.ker)
  have ul : LinearIndependent K u :=
    LinearIndependent.of_comp A.ker.subtype (lv.comp Subtype.val Subtype.val_injective)
  obtain ⟨τ,b,hb⟩ := extend_list ul
  let B := (c.prod b).map e
  refine ⟨κ ⊕ τ,B,?_,?_⟩
  · intro i
    by_cases hit : ∃ j, w j (v i) ≠ 0
    · obtain ⟨j,hj⟩ := hit
      refine ⟨.inl j,?_⟩
      unfold B e T
      rw [paired j i hj,Basis.map_apply,LinearEquiv.ofBijective_apply,
        LinearMap.coprod_apply,Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,map_zero,add_zero]
      exact congrArg (fun y => K ∙ y) (c.constr_basis K x j).symm
    · have ker : v i ∈ A.ker := by
        rw [LinearMap.mem_ker]
        funext j
        exact of_not_not fun h => hit ⟨j,h⟩
      obtain ⟨t,ht⟩ := hb ⟨i,ker⟩
      refine ⟨.inr t,?_⟩
      unfold B e T
      rw [Basis.map_apply,LinearEquiv.ofBijective_apply,
        LinearMap.coprod_apply,Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add,ht]
      rfl
  · intro j
    refine ⟨.inl j,?_⟩
    apply LinearMap.ext
    intro y
    have eq : A y = (e.symm y).1 := by
      rw [← first (e.symm y)]
      exact congrArg A (e.apply_symm_apply y).symm
    unfold B c
    rw [Basis.coord_apply,Basis.map_repr,LinearEquiv.trans_apply,Basis.prod_repr_inl,
      Pi.basisFun_repr,← eq]
    rfl

end Matching

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {δ : ℝ} {p : ℕ} [Fact p.Prime] [Fintype ι] [Fintype κ]
    {v : ι → M} {w : κ → dual M}

/-- The two reduced lists occupy coordinate lines in one basis and
its dual, with the actual reduced inner product as the pairing. No
spanning or cardinality requirement is imposed on either list. -/
theorem compatible (h : Normalized M) (pos : 0 ≤ δ)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (li : LinearIndependent ℝ (fun i => (v i : E)))
    (lj : LinearIndependent ℝ (fun j => (w j : E)))
    (le : ∀ i, ‖(v i : E)‖ ≤ 2 ^ δ) (ld : ∀ j, ‖(w j : E)‖ ≤ 2 ^ δ)
    (row : ∀ j i k, integralPair M (w j) (v i) ≠ 0 → integralPair M (w j) (v k) ≠ 0 → i = k)
    (col : ∀ i j k, integralPair M (w j) (v i) ≠ 0 → integralPair M (w k) (v i) ≠ 0 → j = k) :
    ∃ b : Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M),
      (∀ i, ∃ t, ZMod p ∙ reduce p (v i) = ZMod p ∙ b t) ∧
      (∀ j, ∃ t, perfectPair M p (reduce p (w j)) = b.dualBasis t) := by
  let V := fun i => reduce p (v i)
  let W := fun j => perfectPair M p (reduce p (w j))
  have vl : LinearIndependent (ZMod p) V := independent_mod h Fact.out pos cut li le
  have wl : LinearIndependent (ZMod p) W :=
    (independent_mod (normalized_dual h) Fact.out pos cut lj ld).map'
      (perfectPair M p).toLinearMap (LinearMap.ker_eq_bot.mpr (perfectPair M p).injective)
  have nz (j i) (ne : W j (V i) ≠ 0) : integralPair M (w j) (v i) ≠ 0 := by
    intro e
    apply ne
    unfold W V
    rw [perfectPair_apply,e,Int.cast_zero]
  obtain ⟨τ,b,vb,wb⟩ := match_basis vl wl
    (fun j i k a b => row j i k (nz j i a) (nz j k b))
    (fun i j k a b => col i j k (nz j i a) (nz k i b))
  have : Finite τ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite τ
  have card : Fintype.card τ = finrank ℝ E := by
    rw [← finrank_eq_card_basis b,Module.finrank_baseChange,ZLattice.rank ℝ M]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨b.reindex e,?_,?_⟩
  · intro i
    obtain ⟨t,ht⟩ := vb i
    exact ⟨e t,by rw [Basis.reindex_apply,Equiv.symm_apply_apply]; exact ht⟩
  · intro j
    obtain ⟨t,ht⟩ := wb j
    refine ⟨e t,?_⟩
    change W j = _
    rw [ht]
    apply LinearMap.ext
    intro x
    rw [Basis.dualBasis_apply,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Basis.coord_apply]

/-- Lemma 3.2 at its geometric hypotheses, for arbitrary lists
containing one short representative per distinct line. -/
theorem short_compatible (h : Normalized M) (rank : 2 ≤ finrank ℝ E) (pos : 0 ≤ δ)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (nz : ∀ i, (v i : E) ≠ 0) (nd : ∀ j, (w j : E) ≠ 0)
    (dv : ∀ i k, i ≠ k → ℝ ∙ (v i : E) ≠ ℝ ∙ (v k : E))
    (dw : ∀ j k, j ≠ k → ℝ ∙ (w j : E) ≠ ℝ ∙ (w k : E))
    (le : ∀ i, ‖(v i : E)‖ ≤ 2 ^ δ) (ld : ∀ j, ‖(w j : E)‖ ≤ 2 ^ δ) :
    ∃ b : Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M),
      (∀ i, ∃ t, ZMod p ∙ reduce p (v i) = ZMod p ∙ b t) ∧
      (∀ j, ∃ t, perfectPair M p (reduce p (w j)) = b.dualBasis t) := by
  have two : δ < cTwo := by
    have e : circuitConstant 2 = cTwo := by norm_num [circuitConstant,cTwo]
    exact (small 2 le_rfl rank).trans_eq e
  apply compatible h pos cut (independent h small nz dv le)
    (independent (normalized_dual h) small nd dw ld) le ld
  · intro j i k a b
    exact of_not_not fun ne => dv i k ne (matching h two (ld j) (le i) (le k) a b)
  · intro i j k a b
    exact of_not_not fun ne => dw j k ne (matching_dual h two (le i) (ld j) (ld k) a b)

end Persistence.ShortLines
