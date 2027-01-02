import Persistence.DeformationMatrix

/-!
Pass from arbitrary rational spans to actual integer matrices of section
bases. The number of rows is the ambient rank and the number of columns
is the dimension of the span, including the zero and full sections.
-/
noncomputable section
namespace Persistence.Deformation
open Matrix Submodule Module Finset
open scoped RealInnerProductSpace Matrix
variable {k : ℕ} {t : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Type} [Fintype κ] {w : Fin k → E}

def columns (w : Fin k → E) (A : Matrix (Fin k) κ ℝ) (j : κ) :=
  ∑ i, A i j • w i

private theorem combination (w : Fin k → E) (A : Matrix (Fin k) κ ℝ) (x : κ → ℝ) :
    ∑ j, x j • columns w A j = ∑ i, (A *ᵥ x) i • w i := by
  simp only [columns,Finset.smul_sum,smul_smul,mulVec,dotProduct,Finset.sum_smul]
  rw [sum_comm]
  simp only [mul_comm]

omit [Fintype κ] in
theorem gram_columns (dot : ∀ i j, ⟪w i,w j⟫ = scale k t * ((if i = j then 1 else 0)+t))
    (A : Matrix (Fin k) κ ℝ) :
    gram ℝ (columns w A) = scale k t • raw A t := by
  ext i j
  rw [gram_apply,columns,columns,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,dot]
  have term (a : Fin k) :
      ∑ b, A b j * (A a i * (scale k t * ((if a = b then 1 else 0) + t))) =
        scale k t * (A a i * A a j) + scale k t * (t * A a i) * sums A j := by
    calc
      _ = ∑ b, ((if a = b then scale k t * (A a i * A b j) else 0) +
              scale k t * (t * A a i) * A b j) := by
        apply sum_congr rfl
        intro b _
        split_ifs <;> ring
      _ = _ := by rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sums,mul_sum]
  simp only [term,sum_add_distrib,raw,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,
    Fintype.sum_unique,replicateRow_apply,replicateCol_apply,transpose_apply,smul_eq_mul,
    sums,← sum_mul,← mul_sum]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U : Submodule ℝ E}

theorem section_frame (sp : span ℤ (Set.range w) = M)
    (dot : ∀ i j, ⟪w i,w j⟫ = scale k t * ((if i = j then 1 else 0)+t))
    (hu : Full M U) :
    ∃ A : Matrix (Fin k) (Fin (finrank ℝ U)) ℝ,
      Function.Injective A.mulVec ∧ (∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) ∧
      span ℝ (Set.range (columns w A)) = U ∧
      vol M U ^ 2 = scale k t ^ finrank ℝ U * (raw A t).det := by
  let c := (Module.finBasis ℤ (sect M U)).reindex (finCongr hu.rank)
  choose z hz using fun j => (mem_span_range_iff_exists_fun ℤ).mp
    (show (c j : E) ∈ span ℤ (Set.range w) from sp.ge (c j).2.1)
  let A : Matrix (Fin k) (Fin (finrank ℝ U)) ℝ := Matrix.of fun i j => z j i
  have eq : columns w A = fun j => (c j : E) := by
    funext j
    simpa [columns,A,Int.cast_smul_eq_zsmul] using hz j
  have g : vol M U ^ 2 = (gram ℝ (columns w A)).det := by rw [eq,gram_vol hu c]
  have li : LinearIndependent ℝ (columns w A) :=
    linearIndependent_of_det_gram_ne_zero (by rw [← g]; exact pow_ne_zero _ hu.vol_pos.ne')
  refine ⟨A,?_,fun i j => ⟨z j i,rfl⟩,?_,?_⟩
  · intro x y he
    exact funext (Fintype.linearIndependent_iffₛ.mp li x y
      (by rw [combination,combination,he]))
  · rw [eq,span_basis hu c]
  rw [g,gram_columns dot,det_smul,Fintype.card_fin]

theorem section_bound (sp : span ℤ (Set.range w) = M)
    (dot : ∀ i j, ⟪w i,w j⟫ = scale k t * ((if i = j then 1 else 0)+t))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : Full M U) :
    scale k t ^ finrank ℝ U * (1 + finrank ℝ U * t) ≤ vol M U ^ 2 := by
  obtain ⟨A,inj,int,_,eq⟩ := section_frame sp dot hu
  rw [eq]
  have r := raw_bound inj int ht ht'
  rw [Fintype.card_fin] at r
  exact mul_le_mul_of_nonneg_left r (pow_nonneg (scale_pos ht).le _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem no_axis {A : Matrix (Fin k) κ ℝ} (sp : span ℝ (Set.range (columns w A)) = U)
    (no : ∀ i, w i ∉ U) (i : Fin k) (x : κ → ℝ) : A *ᵥ x ≠ Pi.single i 1 := by
  intro eq
  have mem : ∑ j, x j • columns w A j ∈ U := by
    rw [← sp]
    exact (mem_span_range_iff_exists_fun ℝ).mpr ⟨x,rfl⟩
  rw [combination,eq] at mem
  apply no i
  simpa [Pi.single_apply,ite_smul] using mem

theorem section_free (sp : span ℤ (Set.range w) = M)
    (dot : ∀ i j, ⟪w i,w j⟫ = scale k t * ((if i = j then 1 else 0)+t))
    (ht : 0 ≤ t) (hu : Full M U) (no : ∀ i, w i ∉ U) :
    scale k t ^ finrank ℝ U * ((finrank ℝ U:ℝ) + 1) ≤ vol M U ^ 2 ∧
    (0 < t → vol M U ^ 2 = scale k t ^ finrank ℝ U * ((finrank ℝ U:ℝ) + 1) →
      ∀ V : Submodule ℝ E, (∀ a : Fin k → ℝ, ∑ i, a i = 0 → ∑ i, a i • w i ∈ V) → U ≤ V) := by
  obtain ⟨A,inj,int,sc,eq⟩ := section_frame sp dot hu
  have miss := no_axis sc no
  rw [eq]
  rcases ht.eq_or_lt with e|e
  · subst t
    have h := coordinate_free inj int miss
    rw [Fintype.card_fin] at h
    rw [affine inj,zero_mul,add_zero,mul_one]
    exact ⟨mul_le_mul_of_nonneg_left h (pow_nonneg (scale_pos le_rfl).le _),fun hp => (lt_irrefl _ hp).elim⟩
  have h := raw_free inj int miss e
  rw [Fintype.card_fin] at h
  refine ⟨mul_le_mul_of_nonneg_left h.1 (pow_nonneg (scale_pos ht).le _),?_⟩
  intro _ same V includeZero
  have z := h.2 (mul_left_cancel₀ (pow_ne_zero _ (scale_pos ht).ne') same)
  rw [← sc]
  refine span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact includeZero (fun i => A i j) (congrFun z j)

/-- Coordinate-free cubic sections, with no smallness condition. -/
theorem cube_section (sp : span ℤ (Set.range w) = M) (ho : Orthonormal ℝ w)
    (hu : Full M U) (no : ∀ i, w i ∉ U) :
    (finrank ℝ U:ℝ) + 1 ≤ vol M U ^ 2 := by
  have dot (i j : Fin k) : ⟪w i,w j⟫ = scale k 0 * ((if i = j then 1 else 0)+0) := by
    simp [scale,orthonormal_iff_ite.mp ho]
  simpa [scale] using (section_free sp dot le_rfl hu no).1

theorem cube_cheap (hk : 1 < k) (rk : finrank ℝ E = k)
    (sp : span ℤ (Set.range w) = M) (ho : Orthonormal ℝ w)
    (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ threshold k * dim U) :
    ∃ i, w i ∈ U := by
  by_contra! no
  have pos := finrank_lt_finrank_of_lt nz
  rw [finrank_bot] at pos
  have bound := cube_cutoff hk pos (U.finrank_le.trans_eq rk)
  have lower := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (pow_pos hu.vol_pos 2)).mpr (cube_section sp ho hu no)
  rw [Real.logb_pow,Nat.cast_ofNat] at lower
  unfold cost dim at cheap
  linarith

/-- At the wall every nonzero cheap section without an axis is the
sum-zero hyperplane. This direction uses no hypothesis on its volume. -/
theorem unique_free (hk : 1 < k) (rk : finrank ℝ E = k)
    (sp : span ℤ (Set.range w) = M)
    (dot : ∀ i j, ⟪w i,w j⟫ = scale k (wall k) * ((if i = j then 1 else 0)+wall k))
    (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ threshold k * dim U)
    (no : ∀ i, w i ∉ U) :
    finrank ℝ U = k - 1 ∧ cost M U = threshold k * dim U ∧
    ∀ V : Submodule ℝ E, (∀ a : Fin k → ℝ, ∑ i, a i = 0 → ∑ i, a i • w i ∈ V) → U ≤ V := by
  have ht := wall_pos hk
  have hp := scale_pos (k := k) ht.le
  let i : Fin k := ⟨0,by omega⟩
  have proper : U < ⊤ := lt_top_iff_ne_top.mpr (fun e => no i (by rw [e]; trivial))
  have hi := finrank_lt_finrank_of_lt proper
  rw [finrank_top,rk] at hi
  have pos := finrank_lt_finrank_of_lt nz
  rw [finrank_bot] at pos
  have log : Real.logb 2 ((scale k (wall k) * (1 + wall k)) ^ finrank ℝ U) =
      2 * (threshold k * dim U) := by
    rw [Real.logb_pow,log_line hk,dim]
    ring
  have upper : vol M U ^ 2 ≤ (scale k (wall k) * (1 + wall k)) ^ finrank ℝ U := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (pow_pos hu.vol_pos 2)
      (by positivity),log,Real.logb_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left cheap (by norm_num)
  obtain ⟨low,rigid⟩ := section_free sp dot ht.le hu no
  have rank : finrank ℝ U = k-1 := by
    by_contra ne
    rw [mul_pow] at upper
    exact (wall_strict hk pos (by omega)).not_ge
      (le_of_mul_le_mul_left (low.trans upper) (by positivity))
  have eq : vol M U ^ 2 = scale k (wall k) ^ finrank ℝ U * ((finrank ℝ U:ℝ) + 1) := by
    refine le_antisymm (upper.trans_eq ?_) low
    rw [mul_pow,rank,wall_pow hk,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,sub_add_cancel]
  refine ⟨rank,?_,rigid ht eq⟩
  have log' := congrArg (Real.logb 2) eq
  rw [Real.logb_pow,Nat.cast_ofNat,rank,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,
    sub_add_cancel,log_plane hk] at log'
  rw [cost,dim,rank,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
  linarith only [log']

end Persistence.Deformation
