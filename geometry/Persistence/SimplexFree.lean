import Persistence.SimplexPayment
import Persistence.DeformationFailure
import Persistence.Sharpness
import Persistence.LeftDrop
import Persistence.ThresholdLoss

/-!
CCXXX §7. Simplex failures from an axis or the sum of the columns,
for any prime. The comparison on individual histories applies when
the index budget is less than one prime factor or when the right
residual space is a line.
-/
noncomputable section
namespace Persistence.Payment
open Module Submodule Adaptation FiniteIncidence LatticeFiltration FlagRepresentatives
open scoped TensorProduct
variable {k p : ℕ} [Fact p.Prime]

def vertexBasis (k : ℕ) [NeZero k] : Basis (Fin k) ℤ (Simplex.lattice k) :=
  (Simplex.deletion_basis (Fin.last k)).choose.reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe,Simplex.erase_card,Fintype.card_fin]))

theorem vertex_length [NeZero k] (i : Fin k) :
    ‖(vertexBasis k i : Simplex.space k)‖ = Simplex.radius k := by
  rw [vertexBasis,Basis.reindex_apply,(Simplex.deletion_basis _).choose_spec,Simplex.length]

theorem vertex_sum (k : ℕ) [NeZero k] :
    ((∑ i, vertexBasis k i : Simplex.lattice k) : Simplex.space k) =
      -Simplex.vertex (Fin.last k) := by
  let j := Fin.last k
  let e : (Finset.univ.erase j) ≃ Fin k :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Simplex.erase_card,Fintype.card_fin])
  let b := (Simplex.deletion_basis j).choose
  have eq : ∑ i, vertexBasis k i = ∑ i, b i := by
    simp only [vertexBasis,Basis.reindex_apply]
    exact e.symm.sum_comp b
  rw [eq,Submodule.coe_sum]
  simp only [b,(Simplex.deletion_basis j).choose_spec]
  rw [Finset.sum_coe_sort]
  exact eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans Simplex.center)

theorem constant_nonneg (k : ℕ) [NeZero k] : 0 ≤ circuitConstant k := by
  obtain ⟨full,c⟩ := Simplex.line_cost (Fin.last k)
  exact c ▸ (Simplex.normalized k).nonneg full

/-- The extra line is the negative of the last generator, including in
characteristic two. -/
theorem sum_code [NeZero k] (p : ℕ) [Fact p.Prime] :
    code ((vertexBasis k).baseChange (ZMod p)).equivFun
      (reduce p (∑ i, vertexBasis k i)) = fun _ => 1 := by
  funext j
  rw [code_apply,map_sum,map_sum]
  have eq (i : Fin k) : reduce p (vertexBasis k i) = (vertexBasis k).baseChange (ZMod p) i :=
    ((vertexBasis k).baseChange_apply (ZMod p) i).symm
  simp only [Finset.sum_apply,eq,
    Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,map_one]

theorem simplex_failure [NeZero k] (F : AdaptiveFlags.Flag (Fin p) k) (h : ℕ)
    (test : (∃ i, F.val h (AdaptiveFlags.axis i)) ∨ F.val h (fun _ => 1)) :
    outgoing (preimageGrade
      (residualSpace ((vertexBasis k).baseChange (ZMod p)).equivFun F h)) ⊥ ≤ circuitConstant k := by
  let W := residualSpace ((vertexBasis k).baseChange (ZMod p)).equivFun F h
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp W
  have := discrete_sub d.upper
  have := d.lattice
  have yes (x : Simplex.lattice k) (hit : reduce p x ∈ W)
      (length : ‖(x : Simplex.space k)‖ = Simplex.radius k) :
      outgoing (preimageGrade W) ⊥ ≤ circuitConstant k := by
    have mem := d.residual x
    rw [preimage_residual hp] at mem
    apply (Deformation.vector_bound (mem.mp hit)
      (norm_ne_zero_iff.mp (length.trans_ne (Simplex.radius_pos _).ne'))).trans
    rw [length,Simplex.radius,Real.logb_rpow (by norm_num) (by norm_num)]
  rcases test with ⟨i,hi⟩|hs
  · exact yes (vertexBasis k i) (by rwa [residual_mem,Cubic.code_axis]) (vertex_length i)
  exact yes _ (by rwa [residual_mem,sum_code])
    (by rw [vertex_sum,norm_neg,Simplex.length])

/-- A rank-t target can contain at most t plus the kernel dimension
of the original basis columns. -/
theorem column_cap {E : Type} [NormedAddCommGroup E] {M : Submodule ℤ E}
    [Module.Finite ℤ M] (b : Basis (Fin k) ℤ M)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (I : Set (Fin k)) (Y : Submodule (ZMod p) ((ZMod p ⊗[ℤ] M) ⧸ W))
    (inside : ∀ i ∈ I, W.mkQ (reduce p (b i)) ∈ Y) :
    I.ncard ≤ finrank (ZMod p) Y + finrank (ZMod p) W := by
  classical
  let v := fun i : I => b.baseChange (ZMod p) i.val
  let X := span (ZMod p) (Set.range v)
  have size : finrank (ZMod p) X = I.ncard := by
    have li : LinearIndependent (ZMod p) v :=
      (b.baseChange (ZMod p)).linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card li,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have sub : X.map W.mkQ ≤ Y := by
    apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change W.mkQ (b.baseChange (ZMod p) i.val) ∈ Y
    rw [show b.baseChange (ZMod p) i.val = reduce p (b i.val) from b.baseChange_apply _ _]
    exact inside _ i.property
  have r := (W.mkQ.domRestrict X).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,ker_mkQ,
    ← finrank_map_subtype_eq X _,map_comap_subtype,size] at r
  exact r.ge.trans (Nat.add_le_add (finrank_mono sub) (finrank_mono inf_le_right))

theorem double_lt (hk : 1 < k) : 2 * circuitConstant k < Real.logb 2 p := by
  have h := circuit_cutoff hk (r:=1) (by decide) (by omega)
  have l : (1:ℝ) ≤ Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num)
      (by exact_mod_cast (Fact.out : p.Prime).pos)).mpr (by exact_mod_cast (Fact.out : p.Prime).two_le)
  norm_num [show (1:ℝ)+1 = 2 by norm_num,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  exact h.trans_le l

theorem constant_lt (hk : 1 < k) : circuitConstant k < Real.logb 2 p := by
  let : NeZero k := ⟨by omega⟩
  linarith only [constant_nonneg k,double_lt (p:=p) hk]

theorem cube_axis (hk : 1 < k)
    (F : AdaptiveFlags.Flag (Fin p) k) (h : ℕ)
    (cut : (k : ℝ) * circuitConstant k < Real.logb 2 p ∨ h = k-1)
    (hit : outgoing (preimageGrade (residualSpace (Deformation.cubeCoord hk p) F h)) ⊥ ≤
      circuitConstant k) : ∃ i, F.val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let W := residualSpace (Deformation.cubeCoord hk p) F h
  let b := Deformation.basis hk (le_refl (0:ℝ))
  have ho : Orthonormal ℝ (fun i => (b i : Deformation.Ambient k)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp [b,Deformation.basis_apply,Deformation.dot le_rfl,Deformation.scale]
  by_contra! no
  have miss (i : Fin k) : W.mkQ (reduce p (b i)) ≠ 0 := by
    rw [ne_eq,← LinearMap.mem_ker,ker_mkQ,residual_mem]
    unfold Deformation.cubeCoord b
    rw [Cubic.code_axis]
    exact no i
  rcases cut with cut|rfl
  · obtain ⟨Y,y,bound,_⟩ := column_threshold hk b ho W.mkQ miss (by rwa [ker_mkQ])
    have t := Real.logb_pos (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
    have z := Nat.floor_eq_zero.mpr ((div_lt_one t).mpr cut)
    omega
  obtain ⟨I,Y,_,pos,inc,pay⟩ := concentration hk b ho W.mkQ miss (by rwa [ker_mkQ])
  have cap := column_cap b W I Y inc
  have line : finrank (ZMod p) W = 1 := residual_one _ _ (by omega)
  have : NeZero k := ⟨by omega⟩
  have budget := mul_le_mul_of_nonneg_right
    (show (I.ncard:ℝ) ≤ 2 * finrank (ZMod p) Y by exact_mod_cast (by omega :
      I.ncard ≤ 2 * finrank (ZMod p) Y)) (constant_nonneg k)
  linarith only [pay,budget,mul_lt_mul_of_pos_left (double_lt (p:=p) hk)
    (show (0:ℝ) < finrank (ZMod p) Y by exact_mod_cast pos)]

open PrimeFlags (ChainTuple Schedule Count AmbientEvent)

/-- The last line can be chosen to be the span of the all-ones vector.
No coordinate axis is in it. -/
theorem sum_chain (hk : 1 < k) :
    ∃ L : Chain p k, (observe (prime p) L).val (k-1) (fun _ => 1) ∧
      ¬∃ i, (observe (prime p) L).val (k-1) (AdaptiveFlags.axis i) := by
  let e := LinearEquiv.refl (ZMod p) (Fin k → ZMod p)
  let z := fun _ : Fin k => (1 : ZMod p)
  let U := (ZMod p) ∙ z
  have sub : Ordering.below (kernel (matrix e e) k) (space e U) := by
    rw [kernel_empty _ _ le_rfl]
    intro x hx
    change x = 0 at hx
    rw [hx]
    exact (space e U).zero
  obtain ⟨B,h,le,eq,_⟩ := Ordering.extend (prime p) k le_rfl (matrix e e) sub
  have ok : residualSpace e (AdaptiveFlags.toFlag B) h = U := by
    change decode e (kernel B h) = U
    rw [eq,decode_space]
  have size := residual_rank e (AdaptiveFlags.toFlag B) le
  have nz : z ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,by omega⟩)
  rw [ok,show finrank (ZMod p) U = 1 from finrank_span_singleton nz] at size
  refine ⟨chainOf B,?_⟩
  rw [observe_matrix,← show h = k-1 by omega]
  constructor
  · have one : code e z = fun _ => 1 := by funext i; simp [code_apply,e,z]
    rw [← one,← residual_mem,ok]
    exact mem_span_singleton_self _
  rintro ⟨i,hi⟩
  let y := Pi.basisFun (ZMod p) (Fin k) i
  have yi : code e y = AdaptiveFlags.axis i := by
    funext j
    by_cases h : j = i <;> simp [h,code_apply,AdaptiveFlags.axis,y,e,Pi.basisFun_apply]
  rw [← yi,← residual_mem,ok] at hi
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hi
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨j,hj⟩ := exists_ne i
  have x := congrFun ha i
  have q := congrFun ha j
  simp [y,z,Pi.basisFun_apply,hj] at x q
  exact one_ne_zero (x.symm.trans q)

def cube (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  Pair.passes (Deformation.basis hk (le_refl (0:ℝ))) (Real.logb 2 p - circuitConstant k) p

def simplex (k p : ℕ) [NeZero k] [Fact p.Prime] :=
  Pair.passes (vertexBasis k) (Real.logb 2 p - circuitConstant k) p

variable [NeZero k]

private theorem simplex_test {w : List ℕ} {h : ℕ} (L : ChainTuple p ![1,k])
    (eq : w.reverse = Pair.deletion k h)
    (test : (∃ i, (observe (prime p) (L 1)).val h (AdaptiveFlags.axis i)) ∨
      (observe (prime p) (L 1)).val h (fun _ => 1)) :
    ¬simplex k p w L := by
  have rank : (⊥ : Submodule ℝ (Simplex.space k)) < ⊤ := by
    refine (bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp
      (Simplex.nonzero (Fin.last k)))).trans_le le_top
  rw [simplex,Pair.at_left _ _ rank L eq,sub_sub_cancel,not_lt]
  exact simplex_failure _ h test

omit [NeZero k] in
private theorem cube_test (hk : 1 < k) {w : List ℕ} {h : ℕ}
    (cut : (k : ℝ) * circuitConstant k < Real.logb 2 p ∨ h = k-1)
    (L : ChainTuple p ![1,k]) (eq : w.reverse = Pair.deletion k h)
    (fail : ¬cube hk p w L) :
    ∃ i, (observe (prime p) (L 1)).val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  have rank : (⊥ : Submodule ℝ (Deformation.Ambient k)) < ⊤ :=
    (Deformation.plane_cheap hk).1.trans_le le_top
  rw [cube,Pair.at_left _ _ rank L eq,sub_sub_cancel,not_lt] at fail
  exact cube_axis hk _ h cut fail

theorem cover (hk : 1 < k) (cut : (k : ℝ) * circuitConstant k < Real.logb 2 p)
    {w : List ℕ} (hw : Schedule [1,k] w) (L : ChainTuple p ![1,k]) :
    simplex k p w L → cube hk p w L := by
  obtain ⟨h,_,eq⟩ := Pair.form hw
  exact fun yes => by_contra fun no =>
    simplex_test L eq (Or.inl (cube_test hk (.inl cut) L eq no)) yes

theorem final_cover (hk : 1 < k)
    {w : List ℕ} (eq : w.reverse = Pair.deletion k (k-1)) (L : ChainTuple p ![1,k]) :
    simplex k p w L → cube hk p w L :=
  fun yes => by_contra fun no =>
    simplex_test L eq (Or.inl (cube_test hk (.inr rfl) L eq no)) yes

theorem extra (hk : 1 < k)
    {w : List ℕ} (eq : w.reverse = Pair.deletion k (k-1)) :
    ∃ L : ChainTuple p ![1,k], cube hk p w L ∧ ¬simplex k p w L := by
  obtain ⟨K,hit,no⟩ := sum_chain (p:=p) hk
  let Y : Chain p 1 := chainOf (AdaptiveFlags.GL.identity _ _)
  let L : ChainTuple p ![1,k] := Fin.cases Y (fun i => Fin.cases K (fun a => Fin.elim0 a) i)
  exact ⟨L,by_contra (fun bad => no (cube_test hk (.inr rfl) L eq bad)),simplex_test L eq (.inr hit)⟩

end Persistence.Payment
