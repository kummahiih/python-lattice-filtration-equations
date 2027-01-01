import Persistence.Quotient

/-! CCXXIX §11, step 2. The Schur complement computes the Gram
matrix of the actual orthogonal projections of the new vectors. -/
noncomputable section
namespace Persistence
open Module Submodule
open scoped RealInnerProductSpace Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Submodule ℝ E}
    {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Cross term between the prefix and current block. -/
def crossGram (w : ι → E) (v : κ → E) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ⟪w i,v j⟫

/- The order of the diagonal and cross terms is the row order of
the prefix followed by the new vectors. -/
omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem prefix_gram (w : ι → E) (v : κ → E) :
    Matrix.gram ℝ (Sum.elim w v) =
      Matrix.fromBlocks (Matrix.gram ℝ w) (crossGram w v) (crossGram w v)ᵀ (Matrix.gram ℝ v) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · exact real_inner_comm _ _
  · rfl

/- The normal equations are derived by expanding the actual projection
in a spanning family. No coefficients or residual equations are assumed. -/
omit [DecidableEq ι] in
theorem normal_equations {w : ι → E} (spans : span ℝ (Set.range w) = U) (v : κ → E) :
    ∃ C : Matrix ι κ ℝ, Matrix.gram ℝ w * C = crossGram w v ∧
      Matrix.gram ℝ (fun j => proj U (v j)) = Matrix.gram ℝ v - (crossGram w v)ᵀ * C := by
  have rep (j : κ) : ∃ c : ι → ℝ, ∑ i, c i • w i = U.starProjection (v j) :=
    (mem_span_range_iff_exists_fun ℝ).mp (spans.ge (U.starProjection_apply_mem _))
  choose c eq using rep
  let C := Matrix.of fun i j => c j i
  have dot (x : E) (j : κ) : ⟪x,U.starProjection (v j)⟫ = ∑ i, ⟪x,w i⟫ * C i j := by
    rw [← eq,inner_sum]
    simp only [real_inner_smul_right,C,Matrix.of_apply,mul_comm]
  have orth (x : E) (hx : x ∈ U) (j : κ) : ⟪x,proj U (v j)⟫ = 0 :=
    (mem_orthogonal U _).mp (sub_starProjection_mem_orthogonal (v j)) x hx
  have project (x : E) : proj U x = x - U.starProjection x := rfl
  refine ⟨C,?_,?_⟩
  · ext i j
    have e := orth _ (spans.le (subset_span (Set.mem_range_self i))) j
    rw [project,inner_sub_right,dot,sub_eq_zero] at e
    simpa only [Matrix.mul_apply,Matrix.gram_apply,crossGram,Matrix.of_apply] using e.symm
  · ext i j
    rw [Matrix.gram_apply,project (v i),inner_sub_left,orth _ (U.starProjection_apply_mem _),
        sub_zero,project,inner_sub_right,dot,Matrix.sub_apply,Matrix.gram_apply,Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.transpose_apply,crossGram,Matrix.of_apply,real_inner_comm (w k) (v i)]

theorem schur_of_basis {w : ι → E} (spans : span ℝ (Set.range w) = U)
    (indep : LinearIndependent ℝ w) (v : κ → E) :
    Matrix.gram ℝ (fun j => proj U (v j)) =
      Matrix.gram ℝ v - (crossGram w v)ᵀ * (Matrix.gram ℝ w)⁻¹ * crossGram w v := by
  obtain ⟨C,eq,res⟩ := normal_equations spans v
  have unit : IsUnit (Matrix.gram ℝ w).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr indep)
  have solve : (Matrix.gram ℝ w)⁻¹ * crossGram w v = C := by
    rw [← eq, Matrix.nonsing_inv_mul_cancel_left _ _ unit]
  rw [Matrix.mul_assoc,solve,res]

/-- An arbitrary real basis of the prefix. This includes the empty basis. -/
theorem schur (b : Basis ι ℝ U) (v : κ → E) :
    let w := fun i => (b i : E)
    Matrix.gram ℝ (fun j => proj U (v j)) =
      Matrix.gram ℝ v - (crossGram w v)ᵀ * (Matrix.gram ℝ w)⁻¹ * crossGram w v := by
  apply schur_of_basis
  · change span ℝ (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp,← map_span,b.span_eq,Submodule.map_top,range_subtype]
  exact b.linearIndependent.map' U.subtype U.ker_subtype

omit [Fintype ι] [DecidableEq ι] in
theorem schur_empty (v : κ → E) :
    Matrix.gram ℝ (fun j => proj (⊥ : Submodule ℝ E) (v j)) = Matrix.gram ℝ v := by
  have e := schur (Basis.empty (ι := Empty) (R := ℝ) (⊥ : Submodule ℝ E)) v
  ext i j
  simpa only [Matrix.sub_apply,Matrix.mul_apply,Finset.univ_eq_empty,Finset.sum_empty,sub_zero] using
    congrArg (fun A : Matrix κ κ ℝ => A i j) e

/-- A prefix basis of the actual integral section is sufficient.
Its Gram determinant is the positive squared section covolume. -/
theorem schur_integral [MeasurableSpace E] [BorelSpace E] {M : Submodule ℤ E}
    [DiscreteTopology M] (hu : Full M U) (b : Basis ι ℤ (sect M U)) (v : κ → E) :
    let w := fun i => (b i : E)
    Matrix.gram ℝ (fun j => proj U (v j)) =
      Matrix.gram ℝ v - (crossGram w v)ᵀ * (Matrix.gram ℝ w)⁻¹ * crossGram w v := by
  apply schur_of_basis (span_basis hu b)
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
  rw [← gram_vol hu b]
  exact (pow_pos hu.vol_pos _).ne'

end Persistence
