import Persistence.Scaling
import Persistence.CubicModel

/-! CCXXIX §8 and CCXXX §2. Realize a prescribed mean while keeping
the given normalized lattice as the exact shape of the grade. -/
noncomputable section
namespace Persistence
open Module Submodule Adaptation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Submodule ℤ E}

def prescribed (μ : ℝ) (M : Submodule ℤ E) : Submodule ℤ E :=
  dilate ((2 : ℝ) ^ μ) M

instance prescribed_discrete (μ : ℝ) [DiscreteTopology M] :
    DiscreteTopology (prescribed μ M) := dilate_discrete

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DiscreteTopology M] [IsZLattice ℝ M]

instance prescribed_lattice (μ : ℝ) : IsZLattice ℝ (prescribed μ M) :=
  dilate_lattice M (Real.rpow_pos_of_pos (by norm_num) μ)

theorem prescribed_semistable (μ : ℝ) (h : Normalized M) :
    Semistable (prescribed μ M) := by
  apply (semistable_dilate (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) μ)).mpr
  intro U hu lt
  rw [slope,slope,h.unit,cost_bot,sub_zero,sub_zero,zero_div]
  exact div_nonneg (h.nonneg hu) (sub_pos.mpr (dim_strict lt)).le

theorem prescribed_mean (μ : ℝ) (h : Normalized M) (pos : 0 < finrank ℝ E) :
    slope (prescribed μ M) ⊥ ⊤ = μ := by
  have := finrank_pos_iff.mp pos
  have lt : (⊥ : Submodule ℝ E) < ⊤ := bot_lt_top
  rw [prescribed,slope_dilate (Real.rpow_pos_of_pos (by norm_num) μ) full_bot full_top lt,
    Real.logb_rpow (by norm_num) (by norm_num),slope,h.unit,cost_bot,sub_zero,zero_div,zero_add]

theorem shape_prescribed (μ : ℝ) (h : Normalized M) (pos : 0 < finrank ℝ E) :
    shape (prescribed μ M) = M := by
  rw [shape,shapeScale,prescribed_mean μ h pos,Real.rpow_neg (by norm_num),prescribed]
  have ne := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) μ).ne'
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,e⟩
    change ((2 : ℝ) ^ μ)⁻¹ • ((2 : ℝ) ^ μ • y) = x at e
    rwa [← e,inv_smul_smul₀ ne]
  · exact fun hx => ⟨(2 : ℝ) ^ μ • x,⟨x,hx,rfl⟩,inv_smul_smul₀ ne x⟩

/-- An actual semistable grade with arbitrary mean and cubic shape. -/
theorem prescribed_cube (μ : ℝ) (pos : 0 < finrank ℝ E) :
    Semistable (prescribed μ (Cubic.cube E)) ∧
    slope (prescribed μ (Cubic.cube E)) ⊥ ⊤ = μ ∧
    shape (prescribed μ (Cubic.cube E)) = Cubic.cube E :=
  ⟨prescribed_semistable μ (Cubic.cube_normalized E),
   prescribed_mean μ (Cubic.cube_normalized E) pos,
   shape_prescribed μ (Cubic.cube_normalized E) pos⟩

end Persistence
