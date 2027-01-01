import Persistence.Failure
import Persistence.CubicModel

/-! CCXXX §6. On one-dimensional residual spaces the general joint
test is exactly the sum-of-costs test for two actual short lines. -/
noncomputable section
namespace Persistence
open Module Submodule Adaptation Cubic
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {p : ℕ}

theorem MinimalHit.nonzero {δ : ℝ} {Y : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)}
    (hit : MinimalHit M δ Y) (hp : p.Prime) : Y ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,hu,inc⟩ := hit
  intro eq
  rw [eq] at inc
  have rank := reduction_rank hu.1 hp
  rw [eq_bot_iff.mpr inc,finrank_bot] at rank
  exact hu.2.1.ne (Submodule.finrank_eq_zero.mp rank.symm).symm

theorem minimal_hit_line (hp : p.Prime) {δ : ℝ} {Y : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)}
    (rank : finrank (ZMod p) Y = 1) :
    MinimalHit M δ Y ↔ ∃ U ∈ shortLines M δ, (inside M U).baseChange (ZMod p) = Y := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨U,hu,inc⟩
    have le := finrank_mono inc
    have size := reduction_rank hu.1 hp
    rw [size,rank] at le
    have pos := finrank_lt_finrank_of_lt hu.2.1
    rw [finrank_bot] at pos
    have r : finrank ℝ U = 1 := by omega
    exact ⟨U,⟨hu.1,r,by simpa [dim,r] using hu.2.2.1⟩,
      eq_of_le_of_finrank_eq inc (size.trans (r.trans rank.symm))⟩
  · rintro ⟨U,⟨hu,r,cheap⟩,eq⟩
    refine ⟨U,⟨hu,?_,by simpa [dim,r] using cheap,?_⟩,eq.le⟩
    · exact bot_lt_iff_ne_bot.mpr (fun bad => Nat.one_ne_zero
        (r.symm.trans (Submodule.finrank_eq_zero.mpr bad)))
    intro I _ nz lt
    have lo := finrank_lt_finrank_of_lt nz
    have hi := finrank_lt_finrank_of_lt lt
    rw [finrank_bot] at lo
    omega

variable [IsZLattice ℝ M] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {L : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (hp : p.Prime) (m : Normalized M) (l : Normalized L)
    (left : (⊥ : Submodule ℝ E) < ⊤) (right : (⊥ : Submodule ℝ F) < ⊤)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (Y : Submodule (ZMod p) (ZMod p ⊗[ℤ] L))
    (g : ℝ) (cutE : finrank ℝ E * (Real.logb 2 p - g) < Real.logb 2 p)
    (cutF : finrank ℝ F * (Real.logb 2 p - g) < Real.logb 2 p)
include hp m l left right cutE cutF

theorem line_failure (rw : finrank (ZMod p) (annihilator W) = 1)
    (ry : finrank (ZMod p) Y = 1) :
    ¬ incoming (preimageGrade W) ⊤ < g + outgoing (preimageGrade Y) ⊥ ↔
      ∃ U ∈ shortLines (dual M) (Real.logb 2 p - g),
      ∃ V ∈ shortLines L (Real.logb 2 p - g),
        (inside (dual M) U).baseChange (ZMod p) = annihilator W ∧
        (inside L V).baseChange (ZMod p) = Y ∧
        cost (dual M) U + cost L V ≤ Real.logb 2 p - g := by
  rw [paired_failure hp m l left right W Y g cutE cutF]
  constructor
  · rintro ⟨a,b,ha,hb,sum,lu,lv⟩
    obtain ⟨U,⟨hu,ru,cu⟩,eu⟩ := (minimal_hit_line hp rw).mp lu
    obtain ⟨V,⟨hv,rv,cv⟩,ev⟩ := (minimal_hit_line hp ry).mp lv
    exact ⟨U,⟨hu,ru,by linarith⟩,V,⟨hv,rv,by linarith⟩,eu,ev,by linarith⟩
  · rintro ⟨U,⟨hu,ru,_⟩,V,⟨hv,rv,_⟩,eu,ev,sum⟩
    exact ⟨_,_,(normalized_dual m).nonneg hu,l.nonneg hv,sum,
      (minimal_hit_line hp rw).mpr ⟨U,⟨hu,ru,le_rfl⟩,eu⟩,
      (minimal_hit_line hp ry).mpr ⟨V,⟨hv,rv,le_rfl⟩,ev⟩⟩

theorem safe_zero (zero : annihilator W = ⊥ ∨ Y = ⊥) :
    incoming (preimageGrade W) ⊤ < g + outgoing (preimageGrade Y) ⊥ := by
  by_contra fail
  obtain ⟨a,b⟩ := failure_hits hp m l left right W Y g cutE cutF fail
  exact zero.elim (a.nonzero hp) (b.nonzero hp)

end Persistence
