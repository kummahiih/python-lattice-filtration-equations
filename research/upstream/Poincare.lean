import Untwisted
import New.Reduction.ShortAndEnough
import New.Determinant.Twist.LongForms

/-!
Candidate application for the readable edition, revision 72fead1.
The one-translate proof and short-form specialization adapt parts of
New/Reduction/ShortAndEnough.lean and New/Reduction/MainInequality.lean,
Copyright 2026 Anthropic, PBC. Changes use the full source charge and
a comparison at the selected rank. Apache-2.0, see fixer/LICENSE and fixer/NOTICE.
-/

namespace New.Data
open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
variable {P : Parameters} (D : Data P)

/-- Stop before comparing the two source dimensions. -/
lemma index_full_source (s : D.chosenGL) {k : ℕ} {y : Fin k → D.targetForms}
    (hy : ∀ i, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.SourceForm * D.errorUnit) := by
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.divisibilityError l)
    (fun l ↦ mul_nonneg (by positivity) (D.divisibilityError_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · simp only [mul_assoc _ (D.divisibilityError _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (D.sum_divisibilityError_mul_log_le U) (by positivity)
  let : PadicPlace ι.1 := ι.place
  obtain ⟨j, S, hj, h_index, h_gauge⟩ := D.exists_colengthDvd_gaugeLe_divisibilityError ι.1
  let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
    (D.normalizedPoincare s).restrictScalars _
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  have carry : ColengthDvd M ((D.targetLattice.integralVectors ι).comap A) (ι.1 ^ j) :=
    h_index.comap _ (fun φ hφ ↦ ⟨hφ, φ.prop⟩) fun φ _ hφ ↦
      D.normalizedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦ h_gauge ϑ Ψ hΨ hϑ φ hφ
  have sub : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  exact ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ Set.image_mono sub (hy i),
    carry.map A le_sup_left (map_comap_le A _)⟩

/-- This uses A(a), the one-map carrier, spread and C. No translates
finset, sign lemma for mainAmount or lower bound by half the dimension. -/
theorem selected_inequality : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  letI : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  let E : ℝ := D.f * D.a * D.logB ^ 4
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤ exp (D.mainAmount - D.m * D.totalRemainder + E)}
  have size : (1 + 3 / 2 * (8 * D.b ^ 2)⁻¹ - (D.b ^ 2)⁻¹) * finrank ℂ D.SourceForm ≤
      finrank ℂ D.ramifiedSourceForms := by
    refine le_trans ?_ D.le_finrank_ramifiedSourceForms
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h : (D.b ^ 8)⁻¹ ≤ (D.b ^ 2)⁻¹ / 2 := D.le_of_hasLogBound
    rw [mul_inv]
    linarith only [h, D.f_div_N_sub_one_le, show 0 ≤ (D.b ^ 2)⁻¹ by positivity]
  have small : 4 * (D.b ^ 2)⁻¹ < 1 := D.lt_of_hasLogBound
  refine le_trans (TwistedLattice.compare_images D.targetLattice D.goodPoincare
    D.ramifiedSourceForms D.normalizedPoincare short (H := D.mainAmount) (X := D.m * D.totalRemainder)
    (B := D.logB) (E := E) (C := D.errorUnit) D.le_of_hasLogBound
    (HasLogBound.pos D).le (by unfold E errorUnit; ring) small D.targetDim_pos
    D.isSpread_goodPoincare size D.range_normalizedPoincare D.span_short_integralRamified_eq_top
    ?_ ?_) (show 16 * E ≤ D.f * D.a * D.logB ^ 5 from D.le_of_hasLogBound)
  · intro s k y mem
    exact D.index_full_source s fun i ↦
      Set.image_mono (show short ⊆ D.integralRamified from fun _ h ↦ h.1) (mem i)
  · intro k y δ ind many idx mem
    have hc : D.targetLattice.CovolumeLe y (k * (D.mainAmount - D.m * D.totalRemainder + E)) := by
      refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
      obtain ⟨s, φ, ⟨-, hφ⟩, eq⟩ := mem i
      rw [normSqAt_targetLattice, ← eq]
      exact hφ s σ
    have allow (ι : PrimePadicIso) : D.targetLattice.IsAllowed ι.prime 1 := by
      change Nat.Coprime ι.prime (1 : D.MFoldTwist).normQ
      simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
    exact ⟨TwistedLattice.untwisted_floor (injective_lift_targetLattice (D := D) 1) allow ind idx hc,
      integral_forms_long (D := D) ind many idx hc⟩

end New.Data
