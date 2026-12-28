import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar endgame for either edition. No arithmetic data are used here. -/

namespace SelectedRank

/-- Interpolate the two determinant bounds before using shortness. -/
theorem completion {M D H A E V r δ K : ℝ} (pos : 0 < M) (rank : M ≤ D)
    (short : V ≤ M * (H - r + E)) (long : D * (H - A) ≤ V + 2 * δ + (D - M) * K)
    (gram : 0 ≤ V + 2 * δ) :
    r ≤ E + A + 2 * δ / M + (D - M) * K / D := by
  have dim := pos.trans_le rank
  have mix := mul_le_mul_of_nonneg_left long pos.le
  have rest := mul_nonneg (sub_nonneg.mpr rank) gram
  have upper := mul_le_mul_of_nonneg_left short dim.le
  field_simp
  linarith only [mix, rest, upper]

/-- With the existing index and rank estimates, only a scale comparison remains. -/
theorem finish {M D H E r δ J B q : ℝ} (dim : 0 < D) (rank : M ≤ D)
    (many : (1 - q) * D ≤ M) (share : q ≤ 2⁻¹)
    (idx : δ ≤ D * J) (gram : 0 ≤ M * (H - r + E) + 2 * δ)
    (long : D * (H - 3 * E) ≤ M * (H - r + E) + 2 * δ)
    (scale : 4 * E + 4 * |J| ≤ B) : r ≤ B := by
  have half : D ≤ 2 * M := by linarith only [many, mul_le_mul_of_nonneg_right share dim.le]
  have pos : 0 < M := by linarith only [dim, half]
  have paid : δ ≤ 2 * M * |J| := idx.trans
    ((mul_le_mul_of_nonneg_left (le_abs_self J) dim.le).trans
      (mul_le_mul_of_nonneg_right half (abs_nonneg J)))
  have cmp := completion (K := 0) pos rank le_rfl (by simpa using long :
    D * (H - 3 * E) ≤ M * (H - r + E) + 2 * δ + (D - M) * 0) gram
  have ratio : 2 * δ / M ≤ 4 * |J| := (div_le_iff₀ pos).mpr (by linarith only [paid])
  simp only [mul_zero, zero_div, add_zero] at cmp
  linarith only [cmp, scale, ratio]

end SelectedRank
