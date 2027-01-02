import Persistence.Circuit

/-!
The scalar wall in CCXXX §4. The Gram normalization is on squared
lengths. All logarithmic costs use base two.
-/
noncomputable section
namespace Persistence.Deformation

def wall (k : ℕ) : ℝ := (k : ℝ) ^ ((k : ℝ) - 1)⁻¹ - 1

def scale (k : ℕ) (t : ℝ) : ℝ := (1 + (k : ℝ) * t) ^ (-(k : ℝ)⁻¹)

def threshold (k : ℕ) : ℝ :=
  (Real.logb 2 (1 + wall k) - Real.logb 2 (1 + k * wall k) / k) / 2

variable {k r : ℕ} {a t : ℝ}

theorem scale_pos (ht : 0 ≤ t) : 0 < scale k t :=
  Real.rpow_pos_of_pos (by positivity) _

theorem scale_det (hk : 1 < k) (ht : 0 ≤ t) : scale k t ^ k * (1 + k*t) = 1 := by
  have hp : 0 < 1 + (k:ℝ)*t := by positivity
  rw [scale, Real.rpow_neg hp.le, inv_pow, Real.rpow_inv_natCast_pow hp.le (by omega),
    inv_mul_cancel₀ hp.ne']

theorem wall_pos (hk : 1 < k) : 0 < wall k := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  exact sub_pos.mpr (Real.one_lt_rpow h (inv_pos.mpr (sub_pos.mpr h)))

theorem wall_pow (hk : 1 < k) : (1 + wall k) ^ (k-1) = k := by
  rw [wall, add_sub_cancel, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ k by omega)]
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem wall_le_one (hk : 1 < k) : wall k ≤ 1 := by
  have hp := wall_pos hk
  have h : (k : ℝ) ≤ 2 ^ (k-1) := by
    exact_mod_cast (show k ≤ 2 ^ (k-1) by have := Nat.lt_two_pow_self (n := k-1); omega)
  rw [← wall_pow hk] at h
  linarith only [(pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h]

theorem log_scale (ht : 0 ≤ t) :
    Real.logb 2 (scale k t) = - Real.logb 2 (1 + k*t) / k := by
  rw [scale, Real.logb, Real.logb, Real.log_rpow (by positivity)]
  ring

theorem log_line (hk : 1 < k) :
    Real.logb 2 (scale k (wall k) * (1 + wall k)) = 2 * threshold k := by
  have ht := wall_pos hk
  rw [Real.logb_mul (scale_pos ht.le).ne' (by positivity), log_scale ht.le, threshold]
  ring

theorem sq_le_wall (hk : 1 < k) (ha : 0 < a) (hle : Real.logb 2 a ≤ threshold k) :
    a ^ 2 ≤ scale k (wall k) * (1 + wall k) := by
  have ht := wall_pos hk
  have hq := scale_pos (k := k) ht.le
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),
    Real.logb_pow, log_line hk]
  norm_num
  linarith

theorem sq_eq_wall (hk : 1 < k) (ha : 0 < a) :
    a ^ 2 = scale k (wall k) * (1 + wall k) ↔ Real.logb 2 a = threshold k := by
  have ht := wall_pos hk
  have hq := scale_pos (k := k) ht.le
  rw [← (Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 2)).eq_iff_eq
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)),
    Real.logb_pow, log_line hk]
  norm_num

/-- At the wall the normal eigenvalue equals the lower bound from
the projections of the k vectors across the saturated hyperplane. -/
theorem normal_eq (hk : 1 < k) :
    scale k (wall k) * (1 + k * wall k) *
      (scale k (wall k) * (1 + wall k)) ^ (k-1) = k := by
  rw [mul_pow, wall_pow hk, ← mul_assoc, mul_right_comm _ (1 + k * wall k), ← pow_succ',
    Nat.sub_add_cancel (by omega), scale_det hk (wall_pos hk).le, one_mul]

theorem normal_bound (hk : 1 < k) (ha : 0 < a) (hle : Real.logb 2 a ≤ threshold k) :
    scale k (wall k) * (1 + k * wall k) ≤ k * ((a ^ (k-1))⁻¹) ^ 2 := by
  have ht := wall_pos hk
  have hq := scale_pos (k := k) ht.le
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_mul, mul_comm (k-1),
    pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (sq_le_wall hk ha hle)
    (k-1)) (by positivity)).trans_eq (normal_eq hk)


/-- Strict chord inequality for the logarithm, proved by its supporting
line at the intermediate rank. -/
theorem power_compare (hr : 0 < r) (hrk : r < k) (ht : 0 < t) :
    (1 + (k:ℝ)*t) ^ r < (1 + (r:ℝ)*t) ^ k := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hrk' : (r:ℝ) < k := by exact_mod_cast hrk
  have hp : 0 < 1 + (r:ℝ)*t := by positivity
  have hn : (1 + (r:ℝ)*t)⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one]
    linarith [mul_pos hr' ht]
  have h₀ := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) hn
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (1 + (k:ℝ)*t)/(1 + (r:ℝ)*t) by positivity)
  rw [Real.log_inv] at h₀
  rw [Real.log_div (by positivity) hp.ne'] at h₁
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have eq : ((k:ℝ)-r) * ((1 + (r:ℝ)*t)⁻¹ - 1) +
      (r:ℝ) * ((1 + (k:ℝ)*t)/(1 + (r:ℝ)*t) - 1) = 0 := by field_simp; ring
  linarith only [eq, mul_lt_mul_of_pos_left h₀ (sub_pos.mpr hrk'),
    mul_le_mul_of_nonneg_left h₁ hr'.le]

theorem scale_bound (hk : 1 < k) (hr : r ≤ k) (ht : 0 ≤ t) :
    1 ≤ scale k t ^ r * (1 + (r:ℝ)*t) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    exact (scale_det hk ht).ge
  rcases r.eq_zero_or_pos with h₀|h₀
  · simp [h₀]
  rcases ht.eq_or_lt with h₁|h₁
  · simp [← h₁, scale]
  have hq := scale_pos (k := k) ht
  apply le_of_pow_le_pow_left₀ (n := k) (by omega) (by positivity)
  rw [one_pow, mul_pow, ← pow_mul, mul_comm r k, pow_mul]
  have eq := congrArg (fun x : ℝ => x ^ r) (scale_det hk ht)
  simp only [mul_pow,one_pow] at eq
  exact eq.ge.trans (mul_le_mul_of_nonneg_left (power_compare h₀ h h₁).le (by positivity))

theorem wall_strict (hk : 1 < k) (hr : 0 < r) (hrk : r < k - 1) :
    (1 + wall k) ^ r < (r:ℝ) + 1 := by
  have ht := wall_pos hk
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show k-1 ≠ 0 by omega)).mp
  rw [← pow_mul, mul_comm r (k-1), pow_mul, wall_pow hk]
  have h := power_compare hr hrk (by norm_num : (0:ℝ) < 1)
  rwa [mul_one,mul_one,Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, add_sub_cancel,
    add_comm 1] at h

theorem log_plane (hk : 1 < k) :
    Real.logb 2 (scale k (wall k) ^ (k-1) * k) = 2 * ((k:ℝ)-1) * threshold k := by
  have eq := Real.logb_pow 2 (scale k (wall k) * (1 + wall k)) (k-1)
  rw [mul_pow, wall_pow hk, log_line hk, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at eq
  rw [eq]
  ring

/-- Eliminate the real powers in the total cost at the crossover. -/
theorem threshold_log (hk : 1 < k) :
    2 * k * threshold k = Real.logb 2 (k * (1 + wall k) / (1 + k * wall k)) := by
  have ht := wall_pos hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : (scale k (wall k) * (1 + wall k)) ^ k =
      k * (1 + wall k) / (1 + k * wall k) := by
    rw [eq_div_iff (by positivity), mul_pow, mul_right_comm, scale_det hk ht.le,
      one_mul, ← wall_pow hk, ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [← he, Real.logb_pow, log_line hk]
  ring

theorem threshold_pos (hk : 1 < k) : 0 < threshold k := by
  have ht := wall_pos hk
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hi : 1 < k * (1 + wall k) / (1 + k * wall k) := by
    rw [one_lt_div (by positivity)]
    linarith
  have h := Real.logb_pos (by norm_num : (1:ℝ) < 2) hi
  rw [← threshold_log hk] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem threshold_lt (hk : 1 < k) :
    2 * k * threshold k < Real.logb 2 k := by
  have ht := wall_pos hk
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  rw [threshold_log hk]
  apply Real.logb_lt_logb (by norm_num) (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

/-- The cubic section cutoff holds at the wall in every rank,
without an extra restriction on the prime. -/
theorem cube_cutoff (hk : 1 < k) (hr : 0 < r) (hrk : r ≤ k) :
    2 * r * threshold k < Real.logb 2 ((r:ℝ)+1) := by
  have h := threshold_lt hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rcases hrk.eq_or_lt with he|hl
  · subst r
    exact h.trans (Real.logb_lt_logb (by norm_num) hk' (by linarith))
  have e := power_compare hr hl (by norm_num : (0:ℝ) < 1)
  rw [mul_one,mul_one] at e
  have bound := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) e
  rw [Real.logb_pow,Real.logb_pow,add_comm 1 (r:ℝ)] at bound
  have inc := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hk'
    (show (k:ℝ) < 1+k by linarith)
  apply lt_of_mul_lt_mul_left _ hk'.le
  linarith only [mul_lt_mul_of_pos_left (h.trans inc) hr',bound]

/-- A basis line and the sum-zero hyperplane, in log volume per rank. -/
def lineSlope (k : ℕ) (t : ℝ) : ℝ := Real.logb 2 (scale k t * (1+t)) / 2

def planeSlope (k : ℕ) (t : ℝ) : ℝ :=
  Real.logb 2 (scale k t ^ (k-1) * k) / (2 * ((k:ℝ)-1))

theorem line_slope_strict (hk : 1 < k) : StrictMonoOn (lineSlope k) (Set.Ici 0) := by
  intro s hs t _ h
  change 0 ≤ s at hs
  have ht := hs.trans_lt h
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hq := scale_pos (k := k) hs
  have hv := scale_pos (k := k) ht.le
  unfold lineSlope
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.logb_lt_logb (by norm_num) (by positivity)
  have rat : (1+(k:ℝ)*t)/(1+k*s) < ((1+t)/(1+s))^k := by
    have e := power_compare (by decide : 0 < 1) hk (div_pos (sub_pos.mpr h) (by positivity :
      0 < 1+s))
    rw [pow_one, Nat.cast_one, one_mul, show 1 + (t-s)/(1+s) = (1+t)/(1+s) by
      field_simp; ring] at e
    refine lt_of_le_of_lt ?_ e
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk'.le) hs)
      (mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr h.le))]
  have id (x : ℝ) (hx : 0 ≤ x) :
      (scale k x * (1+x)) ^ k = (1+x)^k / (1 + k*x) := by
    rw [eq_div_iff (by positivity), mul_pow, mul_right_comm, scale_det hk hx, one_mul]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).mp
  rw [id s hs, id t ht.le, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (1+k*t)] at rat
  exact rat

theorem plane_slope_strict (hk : 1 < k) : StrictAntiOn (planeSlope k) (Set.Ici 0) := by
  intro s hs t _ h
  change 0 ≤ s at hs
  have ht := hs.trans_lt h
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hp := sub_pos.mpr hk'
  have hq := scale_pos (k := k) hs
  have hv := scale_pos (k := k) ht.le
  unfold planeSlope
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,
    log_scale hs, log_scale ht.le]
  apply add_lt_add_left
  apply mul_lt_mul_of_pos_left _ hp
  apply div_lt_div_of_pos_right _ (by positivity)
  exact neg_lt_neg (Real.logb_lt_logb (by norm_num) (by positivity) (by nlinarith))

/-- The maximum of the two slopes has a unique minimizer on the entire
nonnegative ray. In particular it lies in the semistable interval [0,1]. -/
theorem crossing (hk : 1 < k) (ht : 0 ≤ t) :
    (lineSlope k t ≤ threshold k ↔ t ≤ wall k) ∧
    (planeSlope k t ≤ threshold k ↔ wall k ≤ t) ∧
    (max (lineSlope k t) (planeSlope k t) ≤ threshold k ↔ t = wall k) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have h₀ : lineSlope k (wall k) = threshold k := by
    rw [lineSlope, log_line hk, mul_div_cancel_left₀ _ (by norm_num)]
  have h₁ : planeSlope k (wall k) = threshold k := by
    rw [planeSlope, log_plane hk, mul_div_cancel_left₀ _ (by have := sub_pos.mpr hk'; positivity)]
  have a := (line_slope_strict hk).le_iff_le (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (wall_pos hk).le)
  have b := (plane_slope_strict hk).le_iff_ge (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (wall_pos hk).le)
  rw [h₀] at a
  rw [h₁] at b
  exact ⟨a,b,by rw [max_le_iff,a,b,← le_antisymm_iff]⟩

open Adaptation

/-- Integer-power comparison for the minimum circuit threshold
through rank seven. -/
theorem circuit_seven (hk : 2 ≤ k) (hle : k ≤ 7) :
    circuitConstant 2 ≤ circuitConstant k := by
  have cmp : (4/3:ℝ)^k ≤ ((k:ℝ)^k / ((k:ℝ)+1)^(k-1))^2 := by
    interval_cases k <;> norm_num
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have e := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)).mpr cmp
  rw [Real.logb_pow,Real.logb_pow,Nat.cast_ofNat] at e
  have eq : circuitConstant 2 = Real.logb 2 (4/3) / 4 := by norm_num [circuitConstant]
  rw [eq,circuitConstant,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem seven_small : 7 * circuitConstant 2 < 1 := by
  have cmp : (4/3:ℝ)^7 < (2:ℝ)^4 := by norm_num
  have e := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) cmp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at e
  norm_num [circuitConstant] at e ⊢
  linarith

theorem seven_strict : threshold 7 < circuitConstant 2 := by
  have h := wall_pow (show 1 < 7 by decide)
  norm_num at h
  have ht := wall_pos (show 1 < 7 by decide)
  have h₀ : (69/50:ℝ) < 1 + wall 7 := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (show (6:ℕ) ≠ 0 by decide)).mp
    rw [h]
    norm_num
  let R := 7 * (1 + wall 7) / (1 + 7 * wall 7)
  have hr : R < 7 * (69/50) / (7 * (69/50) - 6) := by
    unfold R
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have cmp : R^2 < (4/3:ℝ)^7 :=
    lt_trans ((pow_lt_pow_iff_left₀ (by unfold R; positivity) (by norm_num)
      (by decide : (2:ℕ) ≠ 0)).mpr hr) (by norm_num)
  have e := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by unfold R; positivity) cmp
  rw [Real.logb_pow, Real.logb_pow] at e
  have e' := threshold_log (show 1 < 7 by decide)
  norm_num [circuitConstant,R] at e e' ⊢
  linarith

/-- Both strict numerical hypotheses for the rank-seven obstruction,
uniformly for every prime. -/
theorem seven_cutoffs {p : ℕ} (hp : p.Prime) :
    (∀ k, 2 ≤ k → k ≤ 7 → threshold 7 < circuitConstant k) ∧
    7 * threshold 7 < Real.logb 2 p ∧ 7 * circuitConstant 2 < Real.logb 2 p := by
  have h : (1:ℝ) ≤ Real.logb 2 p := by
    have u : (1:ℝ) < 2 := by norm_num
    rw [← Real.logb_self_eq_one u]
    exact (Real.logb_le_logb u (by norm_num) (by exact_mod_cast hp.pos)).mpr
      (by exact_mod_cast hp.two_le)
  exact ⟨fun _ h₁ h₂ => seven_strict.trans_le (circuit_seven h₁ h₂),
    by linarith [seven_strict,seven_small],seven_small.trans_le h⟩

end Persistence.Deformation
