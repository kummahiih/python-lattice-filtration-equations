import Mathlib.Algebra.Field.ZMod
import Persistence.PartialSums

/-!
The section price at an arbitrary prime modification of a Euclidean
lattice. The finite-field map may have any codomain. No cutoff on the
size of a section or on its index is required.
-/
noncomputable section
namespace Persistence.Payment
open Module Submodule Adaptation
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U : Submodule ℝ E}
    {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]

/-- The subspace spanned by the images of the integral section, including
the possibility of a proper nonzero image. -/
def image (H : (ZMod p ⊗[ℤ] M) →ₗ[ZMod p] V) (U : Submodule ℝ E) :=
  ((inside M U).baseChange (ZMod p)).map H

omit [FiniteDimensional (ZMod p) V] [MeasurableSpace E] [BorelSpace E] in
theorem image_index (H : (ZMod p ⊗[ℤ] M) →ₗ[ZMod p] V) (U : Submodule ℝ E) :
    (slice (preimageGrade H.ker) U).toAddSubgroup.relIndex (slice M U).toAddSubgroup =
      Nat.card (image H U) := by
  let f : slice M U →ₗ[ℤ] M :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let g := ((H.restrictScalars ℤ).comp (reduce p)).comp f
  let G := g.toAddMonoidHom
  have hp := (Fact.out : p.Prime)
  have ker : (slice (preimageGrade H.ker) U).toAddSubgroup.addSubgroupOf
      (slice M U).toAddSubgroup = G.ker := by
    ext x
    have e := (preimage_between hp H.ker).residual (f x)
    rw [preimage_residual hp] at e
    exact e.symm
  have range : G.range = (image H U).toAddSubgroup := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨reduce p (f x),tmul_mem_baseChange_of_mem 1
        (show f x ∈ inside M U from x.val.property),rfl⟩
    rintro ⟨z,hz,rfl⟩
    change z ∈ ((inside M U).baseChange (ZMod p) : Set (ZMod p ⊗[ℤ] M)) at hz
    rw [reduce_image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨⟨⟨x.val,hx⟩,x.property⟩,rfl⟩
  rw [AddSubgroup.relIndex,ker,AddSubgroup.index_ker,range]
  rfl

theorem image_cost (H : (ZMod p ⊗[ℤ] M) →ₗ[ZMod p] V) (hu : Full M U) :
    cost (preimageGrade H.ker) U =
      cost M U + finrank (ZMod p) (image H U) * Real.logb 2 p := by
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp H.ker
  have c := cost_index d.upper hu (d.full.mp hu)
  rw [image_index,Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow,Real.logb_pow] at c
  linarith

end Persistence.Payment
