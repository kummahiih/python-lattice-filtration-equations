import Persistence.Frame
import Persistence.Triangle

/-! Exact decomposition of a three-direction Gram determinant
when the first two vectors lie in a fixed subspace. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Submodule ℝ E} {x y : E}

theorem gram_split (hx : x ∈ U) (hy : y ∈ U) (z : E) :
    gram3 x y z = area x y * ‖proj U z‖^2 + gram3 x y (U.starProjection z) := by
  have dot (a : E) (ha : a ∈ U) : ⟪a,z⟫ = ⟪a,U.starProjection z⟫ := by
    have e := (mem_orthogonal U _).mp (sub_starProjection_mem_orthogonal z) a ha
    rwa [inner_sub_right,sub_eq_zero] at e
  have norm : ‖proj U z‖^2 = ‖z‖^2 - ‖U.starProjection z‖^2 := by
    change ‖z-U.starProjection z‖^2 = _
    rw [norm_sub_sq_real,real_inner_comm (U.starProjection z) z,
      dot _ (U.starProjection_apply_mem z),real_inner_self_eq_norm_sq]
    ring
  rw [norm]
  simp [gram3, Matrix.det_fin_three, area]
  rw [real_inner_comm x y, real_inner_comm x z, real_inner_comm y z,
    real_inner_comm x (U.starProjection z), real_inner_comm y (U.starProjection z),
    dot x hx, dot y hy]
  ring

theorem gram_lower (hx : x ∈ U) (hy : y ∈ U) (_pos : 0 < area x y) (z : E) :
    area x y * ‖proj U z‖^2 ≤ gram3 x y z := by
  rw [gram_split hx hy]
  exact le_add_of_nonneg_right (Matrix.posSemidef_gram ℝ ![x,y,U.starProjection z]).det_nonneg

end Persistence.Adaptation
