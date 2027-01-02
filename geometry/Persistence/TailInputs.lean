import Persistence.TailInputsBinary

/-! Exact range and threshold bounds used by the exponential weights
in the comparison of nonzero columns. -/
noncomputable section
namespace Persistence.Payment
open Adaptation
variable {k m p t : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem ratio (hk : 1 < k) (pos : 0 < circuitConstant k) (ht : 1 ≤ t)
    {a b : ℕ} (e : amount k ^ a < (p:ℝ)^(2*b)) :
    a*k*t < b*⌈(t:ℝ) * Real.logb 2 p / circuitConstant k⌉₊ := by
  have cmp := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (pow_pos (amount_pos (by omega)) a) e
  rw [Real.logb_pow,Real.logb_pow,amount_log hk,Nat.cast_mul,Nat.cast_ofNat] at cmp
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have bound : (a:ℝ)*k*t < b*((t:ℝ)*Real.logb 2 p / circuitConstant k) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos]
    linarith only [mul_lt_mul_of_pos_right cmp tp]
  exact_mod_cast bound.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))

theorem tail_inputs (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊) :
    let R := fun t : ℕ => ⌈(t:ℝ) * Real.logb 2 p / circuitConstant k⌉₊
    2 * p^(2*m) ≤ k ∧ (m = 2 → p = 2 → 42 ≤ k) ∧ (m = 1 → p = 3 → 23 ≤ k) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → 5*t < R t ∧ k*t ≤ (m+1)*R t ∧
      (m = 2 → p = 2 → k ≤ 77 → 2*k*t ≤ 5*R t) ∧
      (m = 1 → p = 3 → k ≤ 39 → 3*k ≤ 4*R t)) ∧
    (m = 1 → p = 2 → 12 * (4/3 : ℝ)^k / 2^R 1 < 4/5) := by
  intro R
  obtain ⟨low,high,pos⟩ := cut_ranks hk hm eq
  obtain ⟨ten,scale,bound⟩ := rank_start hk hm low
  have kp : 0 < k := by omega
  refine ⟨scale,?_,?_,?_,?_⟩
  · intro a b
    by_contra! h
    have e := low.trans (amount_mono kp (by omega : k ≤ 41))
    norm_num [amount,a,b] at e
  · intro a b
    by_contra! h
    have e := low.trans (amount_mono kp (by omega : k ≤ 22))
    norm_num [amount,a,b] at e
  · intro t ht le
    have mid : k*t < (m+1) * R t := by
      simpa only [one_mul] using ratio (p:=p) hk pos ht
        (a:=1) (b:=m+1) (by rwa [pow_one])
    refine ⟨?_,mid.le,?_,?_⟩
    · have r := (Nat.mul_le_mul_right t bound).trans_lt mid
      rw [mul_comm 5,mul_assoc] at r
      exact Nat.lt_of_mul_lt_mul_left r
    · intro _ b h
      apply le_of_lt
      apply ratio hk pos ht
      exact (pow_le_pow_left₀ (amount_pos kp).le (amount_mono kp h) _).trans_lt
        (by norm_num [b,amount])
    intro a b h
    have eq1 : t = 1 := by omega
    rw [← Nat.mul_one (3*k),← eq1]
    apply le_of_lt
    apply ratio hk pos ht
    exact (pow_le_pow_left₀ (amount_pos kp).le (amount_mono kp h) _).trans_lt
      (by norm_num [b,amount])
  intro a b
  have hi : k ≤ 41 := by
    by_contra! h
    have e := (amount_mono (by decide : 0 < 42) (by omega : 42 ≤ k)).trans_lt high
    norm_num [a,b,amount] at e
  subst p
  simpa only [R,Nat.cast_one,Nat.cast_ofNat] using binary_bound ten hi pos

end Persistence.Payment
