import Mathlib.Algebra.Field.ZMod
import Persistence.Duality
import Persistence.PartialSums

/-! The dual of the reduction and reduction of the Euclidean dual.
Orthogonal complements of rational sections become coannihilators. -/
noncomputable section
namespace Persistence
open Module Submodule Adaptation
open scoped RealInnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {p : ℕ}

/-- The isomorphism is the actual inner product pairing reduced modulo p. -/
def perfectPair (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] (p : ℕ) :
    (ZMod p ⊗[ℤ] dual M) ≃ₗ[ZMod p] Module.Dual (ZMod p) (ZMod p ⊗[ℤ] M) :=
  LinearEquiv.ofBijective (residuePair M p) (residue_bijective p)

theorem perfectPair_apply (x : dual M) (y : M) :
    perfectPair M p (reduce p x) (reduce p y) = (integralPair M x y : ZMod p) :=
  residue_pair x y

theorem perfectPair_annihilator (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    (annihilator W).map (perfectPair M p).toLinearMap = W.dualAnnihilator :=
  map_comap_eq_of_surjective (perfectPair M p).surjective _

theorem reduction_orthogonal_le (p : ℕ) (U : Submodule ℝ E) :
    (inside M Uᗮ).baseChange (ZMod p) ≤
      ((inside (dual M) U).baseChange (ZMod p) |>.map (perfectPair M p).toLinearMap).dualCoannihilator := by
  intro t ht
  change t ∈ ((inside M Uᗮ).baseChange (ZMod p) : Set (ZMod p ⊗[ℤ] M)) at ht
  rw [reduce_image] at ht
  obtain ⟨y,hy,rfl⟩ := ht
  rw [mem_dualCoannihilator]
  rintro _ ⟨u,hu,rfl⟩
  change u ∈ ((inside (dual M) U).baseChange (ZMod p) : Set (ZMod p ⊗[ℤ] dual M)) at hu
  rw [reduce_image] at hu
  obtain ⟨x,hx,rfl⟩ := hu
  have eq : integralPair M x y = 0 := by
    rw [← Int.cast_eq_zero (α := ℝ),integral_pair]
    exact (mem_orthogonal U y.val).mp hy x.val hx
  rw [LinearEquiv.coe_coe,perfectPair_apply,eq,Int.cast_zero]

variable [MeasurableSpace E] [BorelSpace E]

theorem reduction_orthogonal (hu : Full (dual M) U) (hp : p.Prime) :
    ((inside (dual M) U).baseChange (ZMod p) |>.map (perfectPair M p).toLinearMap).dualCoannihilator =
      (inside M Uᗮ).baseChange (ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Full M Uᗮ := by simpa only [dual_dual] using hu.dual
  let L := (inside (dual M) U).baseChange (ZMod p)
  let d := perfectPair M p
  let A := L.map d.toLinearMap
  have rank := Subspace.finrank_add_finrank_dualCoannihilator_eq A
  unfold A at rank
  have e := (L.equivMapOfInjective d.toLinearMap d.injective).finrank_eq
  rw [← e,Module.finrank_baseChange,ZLattice.rank ℝ M,show finrank (ZMod p) L = finrank ℝ U
    from reduction_rank hu hp] at rank
  apply Eq.symm
  apply eq_of_le_of_finrank_eq (reduction_orthogonal_le p U)
  rw [reduction_rank hc hp]
  exact Nat.add_left_cancel (U.finrank_add_finrank_orthogonal.trans rank.symm)

end Persistence
