import Persistence.Threshold

/-!
CCXXX §9. The wall in rank n eventually lies strictly below every earlier
wall. The proof uses supporting lines of the logarithm at two integer ranks.
-/
noncomputable section
namespace Persistence.Deformation
open Real
variable {k n : ℕ}

private theorem log_wall (hk : 1 < k) :
    ((k:ℝ)-1) * log (1 + wall k) = log k := by
  have e := congrArg log (wall_pow hk)
  rwa [log_pow,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at e

private theorem log_from_below {x : ℝ} (hx : 0 < x) : x - 1 ≤ x * log x := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at e
  have eq := mul_le_mul_of_nonneg_left e hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne'] at eq
  linarith

private theorem sqrt_large (hk : 1024 ≤ k) : 32 ≤ √(k:ℝ) := by
  rw [le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hk

theorem wall_sqrt (hk : 1024 ≤ k) : (k:ℝ) * wall k < √(k:ℝ) := by
  have r := sqrt_large hk
  have h : 1 < k := by omega
  have pk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ik : (1:ℝ) < k := by exact_mod_cast h
  have ht := wall_pos h
  have u := log_le_sub_one_of_pos (show 0 < √(k:ℝ) / 4 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt pk.le] at u
  have l : log k < √(k:ℝ) - 1 := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have t := log_from_below (show 0 < 1+wall k by positivity)
  have t' : ((k:ℝ)-1)*wall k ≤ (1+wall k)*log k := by
    rw [← log_wall h]
    nlinarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr ik.le)]
  have q : √(k:ℝ) * wall k < 1 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ √(k:ℝ)-1)
    have e := t'.trans_lt (mul_lt_mul_of_pos_left l (by positivity))
    nlinarith only [e,congrArg (fun x => x * wall k) (sq_sqrt pk.le)]
  have a := mul_lt_mul_of_pos_left q (sqrt_pos_of_pos pk)
  rwa [← mul_assoc,← sq,sq_sqrt pk.le,mul_one] at a

/-- The factor 1 + k·wall k in the Gram normalization increases at large ranks. -/
theorem rank_wall_mono (hk : 1024 ≤ k) (lt : k < n) :
    (k:ℝ)*wall k < (n:ℝ)*wall n := by
  have ik : 1 < k := by omega
  have ht := wall_pos ik
  have hu := wall_pos (show 1 < n by omega)
  have kn : (k:ℝ) < n := by exact_mod_cast lt
  have pk : (1:ℝ) < k := by exact_mod_cast ik
  have pn : (0:ℝ) < n := by linarith
  have pt : (k:ℝ) * wall k ^ 2 < 1 := by
    have e := pow_lt_pow_left₀ (wall_sqrt hk) (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [sq_sqrt (by positivity),mul_pow] at e
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ k by positivity)
    linarith
  by_contra! h
  have lo : (n:ℝ)-k ≤ (n:ℝ)*(log n - log k) := by
    have e := log_le_sub_one_of_pos (show 0 < (k:ℝ)/n by positivity)
    rw [log_div (by positivity) pn.ne'] at e
    have a := mul_le_mul_of_nonneg_left e pn.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ pn.ne'] at a
    linarith
  have a : (n:ℝ)*log (1+wall n) ≤ (k:ℝ)*wall k := by
    have u := log_le_sub_one_of_pos (show 0 < 1+wall n by positivity)
    rw [add_sub_cancel_left] at u
    exact (mul_le_mul_of_nonneg_left u pn.le).trans h
  have b : (1+wall k)*((n:ℝ)*(log (1+wall n) - log (1+wall k))) ≤
      -((n:ℝ)-k)*wall k := by
    have e := log_le_sub_one_of_pos (show 0 < (1+wall n)/(1+wall k) by positivity)
    rw [log_div (by positivity) (by positivity)] at e
    have u := mul_le_mul_of_nonneg_left e (show 0 ≤ 1+wall k by positivity)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at u
    linarith only [mul_le_mul_of_nonneg_left u pn.le,h]
  rw [← log_wall (show 1 < n by omega),← log_wall ik] at lo
  linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+wall k by positivity),
    mul_le_mul_of_nonneg_left a (show 0 ≤ ((n:ℝ)-k)*(1+wall k) by
      exact mul_nonneg (sub_nonneg.mpr kn.le) (by positivity)),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr pk.le),
    mul_lt_mul_of_pos_left pt (sub_pos.mpr kn)]

private def ratio (k : ℕ) := (k:ℝ)*(1+wall k)/(1+k*wall k)

private theorem ratio_large (hk : 1024 ≤ k) : 1 < log (ratio k) := by
  have ik : 1 < k := by omega
  have t := wall_pos ik
  have lo : (2:ℝ)^3 ≤ ratio k := by
    rw [ratio,le_div_iff₀ (by positivity)]
    have r := sqrt_large hk
    nlinarith only [r,wall_sqrt hk,sq_sqrt (show (0:ℝ) ≤ k by positivity),
      sq_nonneg (√(k:ℝ)-16),mul_nonneg (show (0:ℝ) ≤ k by positivity) t.le]
  have e := log_le_log (by norm_num) lo
  rw [log_pow] at e
  norm_num at e
  linarith only [log_from_below (show (0:ℝ) < 2 by norm_num),e]

private theorem ratio_bound (hk : 1024 ≤ k) (lt : k < n) :
    (k:ℝ) * ratio n ≤ (n:ℝ) * ratio k := by
  have ht := wall_pos (show 1 < k by omega)
  have hu := wall_pos (show 1 < n by omega)
  have kn : (k:ℝ) < n := by exact_mod_cast lt
  have pk : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have a : ratio n ≤ ((n:ℝ)+k*wall k)/(1+k*wall k) := by
    rw [ratio,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)
      (sub_nonneg.mpr (rank_wall_mono hk lt).le)]
  refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (k:ℝ))).trans ?_
  rw [ratio,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr kn.le)
    (show 0 ≤ (k:ℝ)*wall k by positivity)]

private theorem log_ratio (hk : 1 < k) : log (ratio k) = (2 * log 2) * k * threshold k := by
  have eq := threshold_log hk
  rw [logb,← ratio] at eq
  have pos := log_pos (by norm_num : (1:ℝ) < 2)
  linarith only [(eq_div_iff pos.ne').mp eq]

/-- A concrete tail on which the thresholds strictly decrease. -/
theorem threshold_decrease (hk : 1024 ≤ k) (lt : k < n) :
    threshold n < threshold k := by
  have ht := wall_pos (show 1 < k by omega)
  have hu := wall_pos (show 1 < n by omega)
  have kn : (k:ℝ) < n := by exact_mod_cast lt
  have pk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have pn := pk.trans kn
  have rk : 0 < ratio k := by unfold ratio; positivity
  have rn : 0 < ratio n := by unfold ratio; positivity
  have step := log_le_sub_one_of_pos (div_pos rn rk)
  have upper := (div_le_div_iff₀ rk pk).mpr (by
    rw [mul_comm (ratio n)]
    exact ratio_bound hk lt : ratio n * (k:ℝ) ≤ (n:ℝ) * ratio k)
  rw [log_div rn.ne' rk.ne'] at step
  have cmp : (k:ℝ)*log (ratio n) < (n:ℝ)*log (ratio k) := by
    have e := mul_le_mul_of_nonneg_left (step.trans (sub_le_sub_right upper 1)) pk.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ pk.ne'] at e
    linarith only [e,mul_lt_mul_of_pos_left (ratio_large hk) (sub_pos.mpr kn)]
  rw [log_ratio (show 1 < n by omega),log_ratio (show 1 < k by omega)] at cmp
  have pos := log_pos (by norm_num : (1:ℝ) < 2)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * log 2 * k * n by positivity)
  linarith only [cmp]

private theorem ratio_lower (hk : 2 ≤ k) : 1/4 ≤ log (ratio k) := by
  have ht := wall_pos hk
  have pk : (2:ℝ) ≤ k := by exact_mod_cast hk
  have lo : (4/3:ℝ) ≤ ratio k := by
    rw [ratio,le_div_iff₀ (by positivity)]
    nlinarith only [pk,mul_le_mul_of_nonneg_left (wall_le_one hk)
      (by positivity : 0 ≤ (k:ℝ))]
  linarith only [log_le_log (by norm_num) lo,
    log_from_below (show (0:ℝ) < 4/3 by norm_num)]

/-- An explicit sufficient threshold for the scalar comparison alone. -/
theorem threshold_record (hn : 67108864 ≤ n) (hk : 2 ≤ k) (lt : k < n) :
    threshold n < threshold k := by
  rcases le_or_gt 1024 k with h|h
  · exact threshold_decrease h lt
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have small : (k:ℝ) ≤ 1024 := by exact_mod_cast h.le
  have root : 8192 ≤ √(n:ℝ) := by
    rw [le_sqrt (by norm_num) pn.le]
    norm_num
    exact_mod_cast hn
  have a : log (ratio n) < 2 * √(n:ℝ) := by
    have e := threshold_lt (show 1 < n by omega)
    rw [threshold_log (show 1 < n by omega),logb,logb,← ratio,
      div_lt_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))] at e
    have b := log_le_sub_one_of_pos (sqrt_pos_of_pos pn)
    rw [log_sqrt pn.le] at b
    linarith
  have b : (k:ℝ)*log (ratio n) < (n:ℝ)*log (ratio k) := by
    have hi := mul_lt_mul_of_pos_left a pk
    have lo := mul_le_mul_of_nonneg_left (ratio_lower hk) pn.le
    linarith only [hi,lo,mul_le_mul_of_nonneg_right small (sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right root (sqrt_nonneg (n:ℝ)),sq_sqrt pn.le]
  rw [log_ratio (show 1 < n by omega),log_ratio hk] at b
  have pos := log_pos (by norm_num : (1:ℝ) < 2)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * log 2 * k * n by positivity)
  linarith only [b]

theorem threshold_eventually :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ k, 2 ≤ k → k < n → threshold n < threshold k :=
  ⟨67108864,by norm_num,fun _ hn _ hk lt => threshold_record hn hk lt⟩

end Persistence.Deformation
