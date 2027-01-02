import Persistence.TailLarge

/-!
CCXXX §7. Small payment thresholds. Group powers using the stronger
rank comparisons close to the first admissible dimensions.
-/
noncomputable section
namespace Persistence.Payment.Tail
open Finset
variable {p t H h k r m : ℕ}

private theorem limited {x u : ℝ} (a b c : ℕ) (hb : b ≠ 0) (lo : c*b ≤ k)
    (le : k*a ≤ b*r) (hx : 0 ≤ x) (hu : u ≤ 1) (est : (1+x)^b / 2^a ≤ u) :
    decay x k r ≤ u^c := by
  have pos : 0 ≤ (1+x)^b / 2^a := by positivity
  have nz := pos.trans est
  apply le_of_pow_le_pow_left₀ hb (by positivity)
  calc
    _ ≤ ((1+x)^b / 2^a)^k := decay_power hx le
    _ ≤ u^k := pow_le_pow_left₀ pos est _
    _ ≤ (u^c)^b := by rw [← pow_mul]; exact pow_le_pow_of_le_one nz hu lo

private theorem weak_binary (ht : 1 ≤ t) (lt : t ≤ 2) (high : 3 ≤ h)
    (big : 5*t < r) (le : k*t ≤ 3*r) (low : 42 ≤ k)
    (bound : k ≤ 77 → 2*k*t ≤ 5*r) : term 2 k t 3 h r ≤ 3/8 := by
  apply (transfer (by decide : 2 ≤ 2) ht (by omega) high big).trans
  have hx := q_nonneg (t := t) (h := 3) (le_refl 2)
  by_cases sm : k ≤ 77
  · have cmp := bound sm
    rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl
    · have e : decay (q 2 1 3) k r ≤ (1/2)^8 :=
        limited 2 5 8 (by decide) (by omega) (by omega) hx (by norm_num) (by norm_num [q])
      calc
        _ ≤ (2:ℝ)^(3*(1+1)) * (1/2)^8 := by exact mul_le_mul_of_nonneg_left e (by positivity)
        _ ≤ _ := by norm_num
    have e : decay (q 2 2 3) k r ≤ (3/8)^8 :=
      limited 4 5 8 (by decide) (by omega) (by omega) hx (by norm_num) (by norm_num [q])
    calc
      _ ≤ (2:ℝ)^(3*(2+1)) * (3/8)^8 := by exact mul_le_mul_of_nonneg_left e (by positivity)
      _ ≤ _ := by norm_num
  have e : decay (q 2 t 3) k r ≤ (3/4)^26 := by
    apply limited t 3 26 (by decide) (by omega) le hx (by norm_num)
    rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl <;> norm_num [q]
  calc
    _ ≤ (2:ℝ)^(3*(2+1)) * (3/4)^26 := by
      have nz : 0 ≤ decay (q 2 t 3) k r := by unfold decay; positivity
      norm_cast
      gcongr
    _ ≤ _ := by norm_num

theorem two_binary (high : 3 ≤ h) (low : 42 ≤ k) (R : ℕ → ℕ)
    (cut : ∀ t, 1 ≤ t → t ≤ 2 → 5*t < R t ∧ k*t ≤ 3*R t ∧
      (k ≤ 77 → 2*k*t ≤ 5*R t)) :
    ∑ t ∈ Icc 1 2, term 2 k t 3 h (R t) < 4/5 := by
  calc
    _ ≤ ∑ _t ∈ Icc 1 2, (3:ℝ)/8 := by
      apply sum_le_sum
      intro t mem
      obtain ⟨ht,lt⟩ := mem_Icc.mp mem
      obtain ⟨big,le,cmp⟩ := cut t ht lt
      exact weak_binary ht lt high big le low cmp
    _ < _ := by norm_num [Nat.card_Icc]

private theorem five_mono (hp : 5 ≤ p) :
    (p:ℝ)^4 * (7/10)^(p^2) ≤ 5^4 * (7/10)^(5^2) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
    have sc : (p.succ:ℝ) ≤ p*(6/5:ℝ) := by push_cast; linarith
    have xp : p^2+11 ≤ p.succ^2 := by nlinarith
    apply le_trans _ ih
    calc
      _ ≤ ((p:ℝ)*(6/5))^4 * (7/10)^(p^2+11) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) sc _)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) xp) (by positivity) (by positivity)
      _ = (p:ℝ)^4 * (7/10)^(p^2) * ((6/5)^4 * (7/10)^11) := by
        rw [mul_pow,pow_add]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)

theorem one_five (hp : 5 ≤ p) (high : 2 ≤ h) (low : 2*p^2 ≤ k)
    (big : 5 < r) (le : k ≤ 2*r) : term p k 1 2 h r < 4/5 := by
  have hp2 : 2 ≤ p := by omega
  have hx := q_nonneg (t := 1) (h := 2) hp2
  have e : decay (q p 1 2) k r ≤ (7/10)^(p^2) := by
    apply limited 1 2 (p^2) (by decide) (by omega) (by omega) hx (by norm_num)
    have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
    have q1 : q p 1 2 ≤ 1/6 := by rw [first_q hp2]; gcongr; linarith
    calc
      _ ≤ (1+1/6 : ℝ)^2 / 2^1 := by gcongr
      _ ≤ _ := by norm_num
  apply lt_of_le_of_lt (transfer hp2 le_rfl (by decide) high (by omega : 5*1 < r))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity))
  exact lt_of_le_of_lt (five_mono hp) (by norm_num)

theorem one_three (high : 2 ≤ h) (low : 23 ≤ k)
    (big : 5 < r) (le : k ≤ 2*r) (bound : k ≤ 39 → 3*k ≤ 4*r) :
    term 3 k 1 2 h r < 4/5 := by
  apply lt_of_le_of_lt (transfer (by decide : 2 ≤ 3) le_rfl (by decide) high
    (by omega : 5*1 < r))
  have hx := q_nonneg (t := 1) (h := 2) (by decide : 2 ≤ 3)
  by_cases sm : k ≤ 39
  · have cmp := bound sm
    have e : decay (q 3 1 2) k r ≤ (5/16)^5 :=
      limited 3 4 5 (by decide) (by omega) (by omega) hx (by norm_num) (by norm_num [q])
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity)) (by norm_num)
  have e : decay (q 3 1 2) k r ≤ (25/32)^20 :=
    limited 1 2 20 (by decide) (by omega) (by omega) hx (by norm_num) (by norm_num [q])
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity)) (by norm_num)

end Persistence.Payment.Tail
