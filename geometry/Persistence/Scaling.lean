import Persistence.Uniform
import Persistence.Saturation

/-!
CCXXIX §5 and CCXXX §2. Positive dilations preserve rational sections
and translate both endpoint slopes by the same logarithm. In particular
the semistable grade of a filtration has a canonical volume-one copy.
-/
noncomputable section
namespace Persistence
open Module Submodule Adaptation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {U V : Submodule ℝ E} {a : ℝ}

/-- Dilation of the lattice itself in its original Euclidean space. -/
def dilate (a : ℝ) (M : Submodule ℤ E) : Submodule ℤ E :=
  M.map (a • (LinearMap.id : E →ₗ[ℤ] E))

theorem mem_dilate {x : E} : x ∈ dilate a M ↔ ∃ y ∈ M, a • y = x := Iff.rfl

theorem smul_mem_dilate (ha : 0 < a) {x : E} : a • x ∈ dilate a M ↔ x ∈ M := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,eq⟩
  exact (smul_right_injective E ha.ne' eq) ▸ hy

/-- Transport the integral basis or an intermediate subgroup by the same scalar. -/
def dilateEquiv (M : Submodule ℤ E) (ha : 0 < a) : M ≃ₗ[ℤ] dilate a M :=
  M.equivMapOfInjective (a • (LinearMap.id : E →ₗ[ℤ] E)) (smul_right_injective E ha.ne')

@[simp] theorem dilateEquiv_apply (M : Submodule ℤ E) (ha : 0 < a) (x : M) :
    (dilateEquiv M ha x : E) = a • (x : E) := rfl

instance dilate_discrete [DiscreteTopology M] : DiscreteTopology (dilate a M) := by
  by_cases ha : a = 0
  · rw [ha,dilate,zero_smul,Submodule.map_zero]
    infer_instance
  let f : dilate a M → M := fun x => ⟨a⁻¹ • (x : E), by
    obtain ⟨y,hy,e⟩ := mem_dilate.mp x.property
    rwa [← e,inv_smul_smul₀ ha]⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_const.smul continuous_subtype_val).subtype_mk _
  · intro x y he
    exact Subtype.ext (smul_right_injective E (inv_ne_zero ha) (congrArg Subtype.val he))

theorem full_dilate (ha : 0 < a) : Full (dilate a M) U ↔ Full M U := by
  constructor
  · intro h
    refine le_antisymm (span_le.mpr fun _ hx => hx.2) (h.ge.trans (span_le.mpr ?_))
    rintro _ ⟨⟨x,hx,rfl⟩,hu⟩
    exact smul_mem _ a (subset_span (show x ∈ sect M U from ⟨hx,(U.smul_mem_iff ha.ne').mp hu⟩))
  · intro h
    refine le_antisymm (span_le.mpr fun _ hx => hx.2) (h.ge.trans (span_le.mpr ?_))
    intro x hx
    exact (smul_mem_iff _ ha.ne').mp (subset_span
      (show a • x ∈ sect (dilate a M) U from ⟨⟨x,hx.1,rfl⟩,U.smul_mem _ hx.2⟩))

theorem Between.dilate {m : ℕ} (h : Between M N m) (a : ℝ) :
    Between (dilate a M) (dilate a N) m := by
  refine ⟨h.pos,?_,map_mono h.upper⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨m • x,h.lower _ hx,map_nsmul _ _ _⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M]

theorem dilate_lattice (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (ha : 0 < a) : IsZLattice ℝ (dilate a M) := by
  constructor
  have h := (full_dilate (M := M) ha).mpr full_top
  rwa [Full, show sect (dilate a M) ⊤ = dilate a M by ext; simp [sect]] at h

/-- The two inequalities follow by lifting all projected vectors
first by multiplication by a and then by its inverse. -/
theorem cost_dilate (ha : 0 < a) (hu : Full M U) :
    cost (dilate a M) U = cost M U + dim U * Real.logb 2 a := by
  have upper := compare full_bot hu bot_le (fun _ => (full_dilate ha).mpr) ha
    (fun x hx => ⟨a • x,⟨x,hx.1,rfl⟩,proj_smul _ _ _⟩)
  have lower := compare full_bot ((full_dilate ha).mpr hu) bot_le
    (fun _ => (full_dilate ha).mp) (inv_pos.mpr ha) (by
      intro x hx
      obtain ⟨y,hy,e⟩ := mem_dilate.mp hx.1
      exact ⟨y,hy,by rw [← e,proj_smul,inv_smul_smul₀ ha.ne']⟩)
  rw [Real.logb_inv] at lower
  simp only [cost_bot,finrank_bot,Nat.cast_zero,sub_zero] at upper lower
  unfold dim
  linarith

theorem slope_dilate (ha : 0 < a) (hu : Full M U) (hv : Full M V) (lt : U < V) :
    slope (dilate a M) U V = slope M U V + Real.logb 2 a := by
  have ne := (sub_pos.mpr (dim_strict lt)).ne'
  rw [slope, slope, cost_dilate ha hv, cost_dilate ha hu]
  field_simp
  ring

variable [IsZLattice ℝ M]

theorem semistable_dilate (ha : 0 < a) :
    Semistable (dilate a M) ↔ Semistable M := by
  unfold Semistable
  refine forall_congr' fun U => ?_
  rw [full_dilate ha]
  refine forall_congr' fun hu => forall_congr' fun lt => ?_
  rw [slope_dilate ha full_bot full_top (lt.trans_le le_top),
    slope_dilate ha full_bot hu lt,add_le_add_iff_right]

theorem incoming_dilate (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (ha : 0 < a) (pos : 0 < finrank ℝ E) :
    incoming (dilate a M) ⊤ = incoming M ⊤ + Real.logb 2 a := by
  let := dilate_lattice M ha
  have := finrank_pos_iff.mp pos
  have t : (⊥ : Submodule ℝ E) < ⊤ := bot_lt_top
  obtain ⟨U,hu,lt,e,mx⟩ := incoming_attained (M := M) t
  obtain ⟨V,hv,lt',e',mx'⟩ := incoming_attained (M := dilate a M) t
  rw [full_dilate ha] at hv
  have hi := mx V hv lt'
  have lo := mx' U ((full_dilate ha).mpr hu) lt
  rw [slope_dilate ha hv full_top lt'] at e'
  rw [slope_dilate ha hu full_top lt] at lo
  linarith

theorem outgoing_dilate (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (ha : 0 < a) (pos : 0 < finrank ℝ E) :
    outgoing (dilate a M) ⊥ = outgoing M ⊥ + Real.logb 2 a := by
  let := dilate_lattice M ha
  have := finrank_pos_iff.mp pos
  have t : (⊥ : Submodule ℝ E) < ⊤ := bot_lt_top
  obtain ⟨U,hu,lt,e,mn⟩ := outgoing_attained (M := M) t
  obtain ⟨V,hv,lt',e',mn'⟩ := outgoing_attained (M := dilate a M) t
  rw [full_dilate ha] at hv
  have lo := mn V hv lt'
  have hi := mn' U ((full_dilate ha).mpr hu) lt
  rw [slope_dilate ha full_bot hv lt'] at e'
  rw [slope_dilate ha full_bot hu lt] at hi
  linarith

def shapeScale (M : Submodule ℤ E) : ℝ := 2 ^ (- slope M ⊥ ⊤)

theorem shapeScale_pos (M : Submodule ℤ E) : 0 < shapeScale M :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem log_shapeScale (M : Submodule ℤ E) : Real.logb 2 (shapeScale M) = - slope M ⊥ ⊤ :=
  Real.logb_rpow (by norm_num) (by norm_num)

def shape (M : Submodule ℤ E) := dilate (shapeScale M) M

instance shape_discrete : DiscreteTopology (shape M) := dilate_discrete
instance shape_lattice : IsZLattice ℝ (shape M) := dilate_lattice M (shapeScale_pos M)

theorem normalized_shape (h : Semistable M) (pos : 0 < finrank ℝ E) :
    Normalized (shape M) := by
  have := finrank_pos_iff.mp pos
  have t : (⊥ : Submodule ℝ E) < ⊤ := bot_lt_top
  have hs : Semistable (shape M) := (semistable_dilate (shapeScale_pos M)).mpr h
  have z : slope (shape M) ⊥ ⊤ = 0 := by
    rw [shape,slope_dilate (shapeScale_pos M) full_bot full_top t,log_shapeScale,add_neg_cancel]
  have z' : cost (shape M) ⊤ = 0 := by
    rw [slope,div_eq_zero_iff,cost_bot,sub_zero] at z
    exact z.resolve_right (sub_pos.mpr (dim_strict t)).ne'
  refine ⟨z',?_⟩
  intro U hu
  rcases (bot_le : ⊥ ≤ U).eq_or_lt with e|lt
  · rw [← e,cost_bot]
  have cmp := hs U hu lt
  rw [z,slope,cost_bot,sub_zero,le_div_iff₀ (sub_pos.mpr (dim_strict lt)),zero_mul] at cmp
  exact cmp

end Persistence
