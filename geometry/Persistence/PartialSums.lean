import Persistence.Witness
import Persistence.Angles

/-!
CCXXX §6. Minimal nonzero cheap sections, their sums and the actual
reductions of those sums. The slope estimate allows an arbitrary
rational base section. Neither the base nor the sum needs to be proper.
-/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {U V I : Submodule ℝ E} {δ : ℝ} {p : ℕ}

/-- Minimal for inclusion among nonzero rational sections of slope at most δ. -/
def Minimal (M : Submodule ℤ E) (δ : ℝ) (U : Submodule ℝ E) : Prop :=
  Full M U ∧ ⊥ < U ∧ cost M U ≤ δ * dim U ∧
  ∀ I, Full M I → ⊥ < I → I < U → δ * dim I < cost M I

/-- Minimize dimension inside the given section, retaining any
containment test that is monotone under restriction. -/
theorem exists_minimal (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ δ * dim U) :
    ∃ V, Minimal M δ V ∧ V ≤ U := by
  classical
  have ex : ∃ n : ℕ, ∃ V ≤ U, Full M V ∧ ⊥ < V ∧ cost M V ≤ δ * dim V ∧ finrank ℝ V = n :=
    ⟨_, U, le_rfl, hu, nz, cheap, rfl⟩
  obtain ⟨V, vu, hv, nv, cv, dimv⟩ := Nat.find_spec ex
  refine ⟨V, ⟨hv, nv, cv, ?_⟩, vu⟩
  intro I hi ni iv
  by_contra! ci
  exact (finrank_lt_finrank_of_lt iv).not_ge (dimv.le.trans
    (Nat.find_min' ex ⟨I,iv.le.trans vu,hi,ni,ci,rfl⟩))

variable [DiscreteTopology M]

/-- Every residual-space hit can be witnessed by a minimal section.
The converse uses the original prime-modification endpoint test. -/
theorem minimal_residual [IsZLattice ℝ M] (h : Normalized M) (prime : p.Prime)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p) :
    outgoing (preimageGrade W) ⊥ ≤ δ ↔ ∃ U, Minimal M δ U ∧
      (inside M U).baseChange (ZMod p) ≤ W := by
  rw [cheap_residual h prime W rank pos cut]
  constructor
  · rintro ⟨U,hu,nz,cheap,hit⟩
    obtain ⟨V,hv,vu⟩ := exists_minimal hu nz cheap
    have le : inside M V ≤ inside M U := fun x hx => vu (show (x : E) ∈ V from hx)
    exact ⟨V,hv,(baseChange_mono _ le).trans hit⟩
  · rintro ⟨U,hu,hit⟩
    exact ⟨U,hu.1,hu.2.1,hu.2.2.1,hit⟩

/-- A minimal section has no more cost above any of its sections than
the allowance times the additional rank. -/
theorem Minimal.above (hu : Minimal M δ U) (hi : Full M I) (iu : I ≤ U) :
    cost M U - cost M I ≤ δ * (dim U - dim I) := by
  rcases iu.eq_or_lt with rfl | lt
  · simp
  have lower : δ * dim I ≤ cost M I := by
    rcases (bot_le : ⊥ ≤ I).eq_or_lt with eq | nz
    · rw [← eq, cost_bot]
      simp [dim]
    exact (hu.2.2.2 I hi nz lt).le
  linarith [hu.2.2.1]

/-- Adding a minimal witness to an arbitrary rational section does
not increase cost minus allowance times dimension. -/
theorem Minimal.add (hu : Minimal M δ U) (hv : Full M V) :
    cost M (U ⊔ V) - cost M V ≤ δ * (dim (U ⊔ V) - dim V) := by
  have d : dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
    unfold dim
    exact_mod_cast U.finrank_sup_add_finrank_inf_eq V
  rw [show dim (U ⊔ V) - dim V = dim U - dim (U ⊓ V) by linarith]
  linarith [hu.above (hu.1.inf hv) inf_le_left, submodular hu.1 hv]

variable {ι : Type} {F : ι → Submodule ℝ E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A finite subfamily realizes the whole sum, even for an infinitely
indexed list with repeated entries. -/
theorem finite_join (F : ι → Submodule ℝ E) (J : Set ι) :
    ∃ K : Set ι, K.Finite ∧ K ⊆ J ∧ join F K = join F J := by
  have hc := (Submodule.fg_iff_compact (join F J)).mp (isNoetherian_def.mp inferInstance _)
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun i => ⨆ _ : i ∈ J, F i) le_rfl
  refine ⟨↑s ∩ J,s.finite_toSet.inter_of_left J,Set.inter_subset_right,le_antisymm ?_ ?_⟩
  · exact iSup₂_le fun i hi => le_join F hi.2
  · exact hs.trans (iSup₂_le fun i hi => iSup_le fun hj => le_join F ⟨hi,hj⟩)

/-- The base can be chosen independently of the generators. -/
theorem minimal_adjoin (fam : ∀ i, Minimal M δ (F i)) (J : Set ι) (hi : Full M I) :
    Full M (join F J ⊔ I) ∧
    cost M (join F J ⊔ I) - cost M I ≤ δ * (dim (join F J ⊔ I) - dim I) := by
  obtain ⟨K,hK,sub,eq⟩ := finite_join F J
  rw [← eq]
  clear eq sub
  induction K, hK using Set.Finite.induction_on with
  | empty => simpa [join] using hi
  | @insert i K _ _ ih =>
    rw [show join F (insert i K) = F i ⊔ join F K by simp only [join,iSup_insert],sup_assoc]
    exact ⟨(fam i).1.sup ih.1,by linarith [ih.2, (fam i).add ih.1]⟩

/-- CCXXX §6, the stronger relative estimate for each partial sum. -/
theorem minimal_join (fam : ∀ i, Minimal M δ (F i)) (J : Set ι) :
    Full M (join F J) ∧ ∀ I, Full M I → I ≤ join F J →
      cost M (join F J) - cost M I ≤ δ * (dim (join F J) - dim I) := by
  have a := minimal_adjoin fam J (bot_cost (M := M)).1
  rw [sup_bot_eq] at a
  refine ⟨a.1, fun I hi sub => ?_⟩
  simpa only [sup_eq_left.mpr sub] using (minimal_adjoin fam J hi).2

theorem minimal_join_cost (fam : ∀ i, Minimal M δ (F i)) (J : Set ι) :
    cost M (join F J) ≤ δ * dim (join F J) := by
  simpa [cost_bot,dim] using (minimal_join fam J).2 ⊥ (bot_cost (M := M)).1 bot_le

/-- The extra cost of saturating a sum is below a bit if the local
rank budget is below one, irrespective of how many summands are used. -/
theorem minimal_integral (h : Normalized M) (fam : ∀ i, Minimal M δ (F i))
    (pos : 0 ≤ δ) (J : Set ι) (cut : δ * dim (join F J) < 1) :
    inside M (join F J) = join (fun i => inside M (F i)) J := by
  obtain ⟨K,hK,sub,eq⟩ := finite_join F J
  refine le_antisymm ?_ (join_inside_le M F J)
  refine le_trans (b := join (fun i => inside M (F i)) K) ?_
    (iSup₂_le fun i hi => le_join (fun j => inside M (F j)) (sub hi))
  rw [← eq] at cut ⊢
  clear eq sub
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    have hb : inside M ⊥ = ⊥ := by ext; simp [inside]
    simp [join,hb]
  | @insert i K _ _ ih =>
    rw [show join F (insert i K) = F i ⊔ join F K by simp only [join,iSup_insert]] at cut ⊢
    have d : dim (F i ⊔ join F K) + dim (F i ⊓ join F K) = dim (F i) + dim (join F K) := by
      unfold dim
      exact_mod_cast (F i).finrank_sup_add_finrank_inf_eq (join F K)
    have old := (minimal_join fam K).1
    have new := (fam i).1
    have eq := exact_join new old (by
      linarith only [cut,(fam i).above (new.inf old) inf_le_left, minimal_join_cost fam K,
        congrArg (fun z : ℝ => δ * z) d, h.nonneg (new.sup old)])
    rw [eq,show join (fun i => inside M (F i)) (insert i K) =
      inside M (F i) ⊔ join (fun i => inside M (F i)) K by simp only [join,iSup_insert]]
    exact sup_le_sup le_rfl (ih ((mul_le_mul_of_nonneg_left (dim_mono le_sup_right) pos).trans_lt cut))

/-- Reduction of an actual integral sum is the sum of the actual images,
including when the prime divides a saturation index. -/
theorem reduction_join {L : Type} [AddCommGroup L] [Module ℤ L]
    (G : ι → Submodule ℤ L) (J : Set ι) (p : ℕ) :
    (join G J).baseChange (ZMod p) = join (fun i => (G i).baseChange (ZMod p)) J := by
  refine le_antisymm ?_ ?_
  swap
  · exact iSup₂_le fun i hi => baseChange_mono (ZMod p) (le_join G hi)
  rw [baseChange_eq_span, span_le]
  let S := join (fun i => (G i).baseChange (ZMod p)) J
  change (join G J).map (TensorProduct.mk ℤ (ZMod p) L 1) ≤ S.restrictScalars ℤ
  erw [map_le_iff_le_comap]
  exact iSup₂_le fun i hi x hx => le_join (fun i => (G i).baseChange (ZMod p)) hi
    (tmul_mem_baseChange_of_mem 1 hx)

/-- Both integral saturation and reduction of every partial sum at
the one-bit grade cutoff. -/
theorem minimal_exact (h : Normalized M) (fam : ∀ i, Minimal M δ (F i))
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < 1) (J : Set ι) :
    inside M (join F J) = join (fun i => inside M (F i)) J ∧
    ∀ p : ℕ, (inside M (join F J)).baseChange (ZMod p) =
      join (fun i => (inside M (F i)).baseChange (ZMod p)) J := by
  have rank : dim (join F J) ≤ finrank ℝ E := by unfold dim; exact_mod_cast (join F J).finrank_le
  have eq := minimal_integral h fam pos J (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right rank pos).trans_lt cut)
  exact ⟨eq, fun p => by rw [eq, reduction_join]⟩

/-- The reduction of any rational section retains its full rank.
The split inclusion remains injective after base change. -/
theorem reduction_rank (hu : Full M U) (prime : p.Prime) :
    finrank (ZMod p) ((inside M U).baseChange (ZMod p)) = finrank ℝ U := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨K,hK⟩ := complement (inside_saturated M U)
  have eq : ((inside M U).projectionOnto K hK).baseChange (ZMod p) ∘ₗ
      (inside M U).subtype.baseChange (ZMod p) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,projectionOnto_comp_subtype,LinearMap.baseChange_id]
  have inj : Function.Injective ((inside M U).subtype.baseChange (ZMod p)) :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun eq x)
  have e : (inside M U).map M.subtype = sect M U := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  unfold baseChange
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_baseChange,
    ((inside M U).equivMapOfInjective M.subtype M.subtype_injective).finrank_eq,e,hu.rank]

/-- Nonzero witnesses stay nonzero in the residue space. -/
theorem Minimal.nonzero_reduction (hu : Minimal M δ U) (prime : p.Prime) :
    ⊥ < (inside M U).baseChange (ZMod p) := by
  have : Fact p.Prime := ⟨prime⟩
  apply bot_lt_iff_ne_bot.mpr
  intro eq
  have d := reduction_rank hu.1 prime
  rw [eq, finrank_bot] at d
  exact hu.2.1.ne (Submodule.finrank_eq_zero.mp d.symm).symm

/-- The actual minimal witnesses constitute a finite family. -/
theorem minimal_finite (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (δ : ℝ) (pos : 0 ≤ δ) : {U | Minimal M δ U}.Finite := by
  refine (finite_sections (M := M) (2 ^ (δ * finrank ℝ E))).subset ?_
  intro U hu
  refine ⟨hu.1, ?_⟩
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hu.1.vol_pos (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact hu.2.2.1.trans (mul_le_mul_of_nonneg_left (by unfold dim; exact_mod_cast U.finrank_le) pos)

/-- A proper partial sum has at most ambient rank minus one. -/
theorem minimal_proper_cost (fam : ∀ i, Minimal M δ (F i)) (pos : 0 ≤ δ)
    (J : Set ι) (proper : join F J < ⊤) :
    cost M (join F J) ≤ (finrank ℝ E - 1 : ℝ) * δ := by
  have rank := finrank_lt_finrank_of_lt proper
  rw [finrank_top] at rank
  have le : dim (join F J) ≤ (finrank ℝ E : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    unfold dim
    exact_mod_cast Nat.succ_le_of_lt rank
  rw [mul_comm]
  exact (minimal_join_cost fam J).trans (mul_le_mul_of_nonneg_left le pos)

/-- The dimension of a sum of reduced witnesses is the real dimension
of the original sum, including at the ambient space. -/
theorem minimal_reduction_rank (h : Normalized M) (fam : ∀ i, Minimal M δ (F i))
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < 1) (J : Set ι) (prime : p.Prime) :
    finrank (ZMod p) (join (fun i => (inside M (F i)).baseChange (ZMod p)) J) =
      finrank ℝ (join F J) := by
  rw [← (minimal_exact h fam pos cut J).2 p]
  exact reduction_rank (minimal_join fam J).1 prime

end Persistence.Adaptation
