import Persistence.TailTransfer

/-!
CCXXX §7. Uniform estimates on the geometric factor after passing
to height m + 1. No independence between different subspaces is used.
-/
noncomputable section
namespace Persistence.Payment.Tail

variable {p t H h k r : ℕ}

theorem scale_q (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t ≤ H) :
    q p t H ≤ 1 / (p:ℝ)^(H-t) := by
  have hp' := base hp
  have pos : 0 < (p:ℝ)^t-1 := sub_pos.mpr (one_lt_pow₀ hp' (by omega))
  rw [le_div_iff₀ (by positivity)]
  exact (switch hp ht lt).trans_eq (div_self pos.ne')

theorem first_q (hp : 2 ≤ p) : q p 1 2 = 1 / ((p:ℝ)+1) := by
  have hp' := base hp
  have pos : 0 < (p:ℝ)^2-1 := sub_pos.mpr (one_lt_pow₀ hp' (by omega))
  unfold q
  rw [div_eq_div_iff pos.ne' (by positivity)]
  ring

private theorem next_q (hp : 2 ≤ p) (pos : 0 < H) : q p t (H+1) ≤ q p t H / 2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by norm_num)]
  have sw := switch (t := t) hp pos (Nat.le_succ H)
  rw [show H.succ - H = 1 by omega, pow_one] at sw
  exact le_trans (mul_le_mul_of_nonneg_left hp' (q_nonneg hp)) sw

private theorem half (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) :
    q p t H ≤ 1/2 := by
  apply (scale_q hp ht lt.le).trans
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  gcongr
  exact hp'.trans (le_self_pow₀ (base hp).le (by omega))

def ratio (p t H : ℕ) := (1+q p t H)^H / 2^t

private theorem decrease (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) :
    ratio p t (H+1) ≤ ratio p t H := by
  let x := q p t H
  have hx : 0 ≤ x := q_nonneg hp
  have hx' : x ≤ 1/2 := half hp ht lt
  have hy : 0 ≤ q p t (H+1) := q_nonneg hp
  have down : q p t (H+1) ≤ x/2 := next_q hp (by omega)
  have a : (1+x/2)^3 ≤ (1+x)^2 := by
    nlinarith only [hx,sq_nonneg x,mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
  unfold ratio
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (1+x/2)^(H+1) := by gcongr
    _ = (1+x/2)^(H-2) * (1+x/2)^3 := by rw [← pow_add, show H-2+3 = H+1 by omega]
    _ ≤ (1+x)^(H-2) * (1+x)^2 := by gcongr; linarith
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private theorem reduce (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) (hi : H ≤ h) :
    ratio p t h ≤ ratio p t H := by
  induction h, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ h hi ih => exact (decrease hp ht (by omega)).trans ih

private theorem coarse (hp : 2 ≤ p) (ht : 3 ≤ t) :
    ratio p t (t+1) ≤ (3/2)^4 / 2^3 := by
  have e := half (t := t) hp (by omega) (Nat.lt_succ_self t)
  have pos := q_nonneg (t := t) (h := t+1) hp
  calc
    _ ≤ (3/2 : ℝ)^(t+1) / 2^t := by unfold ratio; gcongr; linarith
    _ = (3/2) * (3/4 : ℝ)^t := by
      rw [pow_succ', mul_div_assoc, ← div_pow]; norm_num
    _ ≤ (3/2) * (3/4 : ℝ)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
        (by norm_num)
    _ = _ := by norm_num

theorem large (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H) (high : 4 ≤ H) :
    (ratio p t H)^5 ≤ 1/2^3 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pos : 0 ≤ ratio p t H := by
    have := q_nonneg (t := t) (h := H) hp
    unfold ratio
    positivity
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl|rfl|ht'
  · have e := reduce hp ht (by decide : 1 < 4) high
    have q1 : q p 1 4 ≤ 1/15 := by
      have s : 0 < (p:ℝ)^4-1 := sub_pos.mpr (one_lt_pow₀ (base hp) (by omega))
      unfold q
      rw [div_le_div_iff₀ s (by norm_num), pow_one]
      have a : 15 ≤ ((p:ℝ)+1)*((p:ℝ)^2+1) := by
        calc
          _ = ((2:ℝ)+1)*(2^2+1) := by norm_num
          _ ≤ _ := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (base hp).le)]
    have u := q_nonneg (t := 1) (h := 4) hp
    calc
      _ ≤ ((1+1/15 : ℝ)^4 / 2^1)^5 := by
        apply pow_le_pow_left₀ pos
        apply e.trans
        unfold ratio
        gcongr
      _ ≤ _ := by norm_num
  · have e := reduce hp ht (by decide : 2 < 4) high
    have q2 : q p 2 4 ≤ 1/2^2 := by
      apply (scale_q hp ht (by decide : 2 ≤ 4)).trans
      change 1 / (p:ℝ)^2 ≤ _
      gcongr
    have u := q_nonneg (t := 2) (h := 4) hp
    calc
      _ ≤ ((1+1/2^2 : ℝ)^4 / 2^2)^5 := by
        apply pow_le_pow_left₀ pos
        apply e.trans
        unfold ratio
        gcongr
      _ ≤ _ := by norm_num
  · have e := (reduce hp ht (Nat.lt_succ_self t) lt).trans (coarse hp ht')
    apply (pow_le_pow_left₀ pos e 5).trans
    norm_num

theorem medium (hp : 3 ≤ p) (ht : 1 ≤ t) (lt : t < 3) :
    (ratio p t 3)^5 ≤ 1/2^2 := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 2 ≤ p := by omega
  have u := q_nonneg (t := t) (h := 3) h2
  rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl
  · have e : q p 1 3 ≤ 1/3^2 := by
      apply (scale_q h2 ht lt.le).trans
      change 1 / (p:ℝ)^2 ≤ _
      gcongr
    calc
      _ ≤ ((1+1/3^2 : ℝ)^3 / 2^1)^5 := by unfold ratio; gcongr
      _ ≤ _ := by norm_num
  · have e : q p 2 3 ≤ 1/3^1 := by
      apply (scale_q h2 ht lt.le).trans
      change 1 / (p:ℝ)^1 ≤ _
      gcongr
    calc
      _ ≤ ((1+1/3^1 : ℝ)^3 / 2^2)^5 := by unfold ratio; gcongr
      _ ≤ _ := by norm_num

end Persistence.Payment.Tail
