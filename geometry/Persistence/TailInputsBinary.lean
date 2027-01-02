import Persistence.TailInputsRank

/-! The exceptional binary interval in the all-prime inequality. Each
case is reduced to two strict natural power comparisons in the kernel. -/
noncomputable section
namespace Persistence.Payment
open Adaptation
variable {k : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem binary_powers (lo : 10 ≤ k) (hi : k ≤ 41) :
    ∃ r : ℕ, (k^k)^r < 2^(2*k) * ((k+1)^(k-1))^r ∧
      15 * 4^k < 3^k * 2^(r+1) := by
  interval_cases k
  · exact ⟨8,by decide⟩
  · exact ⟨8,by decide⟩
  · exact ⟨8,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨10,by decide⟩
  · exact ⟨10,by decide⟩
  · exact ⟨10,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨12,by decide⟩
  · exact ⟨12,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨13,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨15,by decide⟩
  · exact ⟨15,by decide⟩
  · exact ⟨15,by decide⟩
  · exact ⟨16,by decide⟩
  · exact ⟨16,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨18,by decide⟩
  · exact ⟨18,by decide⟩
  · exact ⟨18,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨20,by decide⟩
  · exact ⟨20,by decide⟩
  · exact ⟨20,by decide⟩

theorem binary_bound (lo : 10 ≤ k) (hi : k ≤ 41) (pos : 0 < circuitConstant k) :
    12 * (4/3 : ℝ)^k / 2^⌈(1:ℝ) * Real.logb 2 2 / circuitConstant k⌉₊ < 4/5 := by
  obtain ⟨r,one,two⟩ := binary_powers lo hi
  have high : amount k ^ r < (2:ℝ)^(2*k) := by
    rw [amount,div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast one
  have a := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (pow_pos (amount_pos (by omega)) r) high
  rw [Real.logb_pow,Real.logb_pow,amount_log (by omega),Nat.cast_mul,Nat.cast_ofNat] at a
  have bound : r + 1 ≤ ⌈(1:ℝ) * Real.logb 2 2 / circuitConstant k⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ pos,one_mul]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * (k:ℝ))
    linarith
  have b : 15 * (4/3 : ℝ)^k < 2^(r+1) := by
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm _ ((3:ℝ)^k)]
    exact_mod_cast two
  rw [div_lt_iff₀ (by positivity)]
  linarith only [b,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) bound]

end Persistence.Payment
