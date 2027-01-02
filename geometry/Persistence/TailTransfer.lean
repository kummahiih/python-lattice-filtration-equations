import Persistence.SimplexPayment

/-!
CCXXX §7. Reduce the weighted upper bound for concentration in a
fixed dimension to the first height above the payment threshold.
-/
noncomputable section
namespace Persistence.Payment.Tail

variable {p t H h r k : ℕ}

def q (p t h : ℕ) : ℝ := ((p:ℝ)^t-1) / ((p:ℝ)^h-1)

def decay (x : ℝ) (k r : ℕ) : ℝ := (1+x)^k / 2^r

def term (p k t H h r : ℕ) : ℝ :=
  (p:ℝ)^h * ((p:ℝ)^h-1)^t * (1+q p t h * (p:ℝ)^(h-H))^k / (1+(p:ℝ)^(h-H))^r

theorem base (hp : 2 ≤ p) : 1 < (p:ℝ) := by exact_mod_cast hp

theorem q_nonneg (hp : 2 ≤ p) : 0 ≤ q p t h := by
  have hp' := (base hp).le
  exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hp')) (sub_nonneg.mpr (one_le_pow₀ hp'))

theorem switch (hp : 2 ≤ p) (pos : 0 < H) (hi : H ≤ h) :
    q p t h * (p:ℝ)^(h-H) ≤ q p t H := by
  have hp' := base hp
  have X : 0 < (p:ℝ)^H - 1 := sub_pos.mpr (one_lt_pow₀ hp' pos.ne')
  have Y : 0 < (p:ℝ)^h - 1 := sub_pos.mpr (one_lt_pow₀ hp' (by omega))
  unfold q
  rw [div_mul_eq_mul_div, div_le_div_iff₀ Y X, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (one_le_pow₀ hp'.le))
  rw [mul_sub, ← pow_add, Nat.sub_add_cancel hi, mul_one]
  exact sub_le_sub_left (one_le_pow₀ hp'.le) _

private theorem scale (x : ℝ) (hx : 1 ≤ x) (ht : 1 ≤ t) (big : 5*t < r) :
    2^r * x^(t+2) ≤ (1+x)^r := by
  have e : 2*(t+2) + (r-2*(t+2)) = r := by omega
  have a : 2^2 * x ≤ (1+x)^2 := by nlinarith [sq_nonneg (x-1)]
  calc
    _ = (2^2 * x)^(t+2) * 2^(r-2*(t+2)) := by
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, e]
    _ ≤ ((1+x)^2)^(t+2) * (1+x)^(r-2*(t+2)) := by gcongr; linarith
    _ = _ := by rw [← pow_mul, ← pow_add, e]

theorem transfer_aux (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) (hi : H ≤ h)
    (big : 5*t < r) :
    term p k t H h r ≤ (p:ℝ)^(H*(t+1)) * decay (q p t H) k r / (p:ℝ)^(h-H) := by
  have hp' := (base hp).le
  have hpos : (0:ℝ) < p := by linarith
  have hx := q_nonneg (t := t) (h := h) hp
  have hy := q_nonneg (t := t) (h := H) hp
  have hz : 0 ≤ (p:ℝ)^h - 1 := sub_nonneg.mpr (one_le_pow₀ hp')
  have sw := switch (t := t) hp (by omega) hi
  have sc := scale ((p:ℝ)^(h-H)) (one_le_pow₀ hp') ht big
  calc
    _ ≤ (p:ℝ)^h * ((p:ℝ)^h)^t * (1+q p t H)^k / (2^r * ((p:ℝ)^(h-H))^(t+2)) := by
      unfold term
      gcongr
      exact sub_le_self _ zero_le_one
    _ = _ := by
      have hh : (p:ℝ)^h = (p:ℝ)^H * (p:ℝ)^(h-H) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hh, pow_mul, pow_succ ((p:ℝ)^H), pow_succ ((p:ℝ)^(h-H)),
        pow_succ ((p:ℝ)^(h-H)), mul_pow, decay]
      field_simp

theorem transfer (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) (hi : H ≤ h)
    (big : 5*t < r) :
    term p k t H h r ≤ (p:ℝ)^(H*(t+1)) * decay (q p t H) k r := by
  have hy := q_nonneg (t := t) (h := H) hp
  apply (transfer_aux hp ht lt hi big).trans
  unfold decay
  exact div_le_self (by positivity) (one_le_pow₀ (base hp).le)

theorem binary (hi : 2 ≤ h) (big : 5 < r) :
    term 2 k 1 2 h r ≤ 12 * (4/3 : ℝ)^k / 2^r := by
  rcases hi.eq_or_lt with hh|hh
  · subst h
    norm_num [term, q]
  apply (transfer_aux (by decide : 2 ≤ 2) le_rfl (by decide) hi (by omega : 5*1 < r)).trans
  have e : (2:ℝ) ≤ 2^(h-2) := le_self_pow₀ (by norm_num) (by omega)
  norm_num [decay,q]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 12 * (4/3 : ℝ)^k / 2^r * 2 := by
      field_simp
      norm_num
    _ ≤ _ := by gcongr

end Persistence.Payment.Tail
