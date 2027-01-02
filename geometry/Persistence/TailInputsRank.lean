import Persistence.SimplexPayment

/-! CCXXX §7. Range of ranks for the paying case. The consecutive
ratio of k^k / (k+1)^(k-1) is a power of 1 + 1/(k(k+2)). -/
noncomputable section
namespace Persistence.Payment
open Adaptation
variable {k m p : ℕ}

def amount (k : ℕ) := (k:ℝ)^k / ((k:ℝ)+1)^(k-1)

theorem amount_pos (hk : 0 < k) : 0 < amount k := by unfold amount; positivity

theorem amount_log (hk : 1 < k) :
    Real.logb 2 (amount k) = 2 * k * circuitConstant k := by
  have : 0 < k := by omega
  rw [circuitConstant,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem amount_mono {l : ℕ} (hk : 0 < k) (kl : k ≤ l) : amount k ≤ amount l := by
  induction l, kl using Nat.le_induction with
  | base => exact le_rfl
  | succ n le ih =>
    refine ih.trans ?_
    have hn : 0 < n := by omega
    rw [amount,amount,Nat.add_sub_cancel,Nat.cast_succ,div_le_div_iff₀
      (by positivity) (by positivity),← mul_pow,← pow_add,
      show n + 1 + (n-1) = 2 * n by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

/-- Two explicit factors and Bernoulli's inequality on the rest. -/
theorem twice_amount (hk : 5 ≤ k) : 2 * amount k ≤ k := by
  have pk : (5:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < k := by linarith
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / k by
    exact le_trans (by norm_num) (by positivity : 0 ≤ (1:ℝ)/k)) (k-3)
  rw [Nat.cast_sub (show 3 ≤ k by omega),Nat.cast_ofNat] at e
  have bound : 2 ≤ (1 + (1:ℝ) / k) ^ (k-1) := by
    rw [show k-1 = k-3+2 by omega,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity))
    field_simp
    nlinarith
  rw [show 1 + (1:ℝ) / k = ((k:ℝ)+1) / k by field_simp,div_pow,
    le_div_iff₀ (by positivity)] at bound
  rw [amount,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have r := mul_le_mul_of_nonneg_left bound pos.le
  rwa [← mul_assoc,mul_comm (k:ℝ),mul_assoc,← pow_succ',
    Nat.sub_add_cancel (by omega)] at r

variable [Fact p.Prime]

theorem cut_ranks (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊) :
    (p:ℝ)^(2*m) ≤ amount k ∧ amount k < (p:ℝ)^(2*(m+1)) ∧ 0 < circuitConstant k := by
  have hp := (Fact.out : p.Prime)
  have pl : 0 < Real.logb 2 p := Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)
  have pk : 0 < k := by omega
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  let D := (k:ℝ) * circuitConstant k / Real.logb 2 p
  have low : (m:ℝ) ≤ D := (Nat.le_floor_iff' (by omega : m ≠ 0)).mp eq.le
  have high : D < (m:ℝ) + 1 := by rw [eq]; exact Nat.lt_floor_add_one _
  have l := (le_div_iff₀ pl).mp low
  have u := (div_lt_iff₀ pl).mp high
  have pp := hp.pos
  refine ⟨?_,?_,pos_of_mul_pos_right ((mul_pos pm pl).trans_le l) (by positivity)⟩
  · rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (amount_pos pk),
      amount_log hk,Real.logb_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (amount_pos pk) (by positivity),
    amount_log hk,Real.logb_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]
  linarith

theorem rank_start (hk : 1 < k) (hm : 1 ≤ m)
    (low : (p:ℝ)^(2*m) ≤ amount k) :
    10 ≤ k ∧ 2 * p^(2*m) ≤ k ∧ 5*(m+1) ≤ k := by
  have hp := (Fact.out : p.Prime)
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ten : 10 ≤ k := by
    by_contra! h
    have big := (pow_le_pow_left₀ (by norm_num) p2 (2*m)).trans low
    have a := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ 2*m)).trans
      (big.trans (amount_mono (by omega) (by omega : k ≤ 9)))
    norm_num [amount] at a
  have scale : 2 * p^(2*m) ≤ k := by
    exact_mod_cast (mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 2 by norm_num)).trans
      (twice_amount (by omega))
  refine ⟨ten,scale,?_⟩
  by_cases a : m = 1
  · omega
  have two : 2 ≤ m := by omega
  have f : 5 * (m+1) ≤ 2 * 2^(2*m) := by
    clear low scale a hm
    induction m, two using Nat.le_induction with
    | base => decide
    | succ i e ih =>
      rw [Nat.mul_add 2,Nat.mul_one,pow_add]
      omega
  exact f.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp.two_le _)).trans scale)

end Persistence.Payment
