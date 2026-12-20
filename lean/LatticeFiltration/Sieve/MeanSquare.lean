import Std.Tactic

/-! Arithmetic of an anchored odd row and its finite binary readout.
The graph-to-row identification and the real-variable estimates are external. -/
namespace Sieve.MeanSquare

/-- After pairing one odd cofactor with each even cofactor, at most one remains. -/
theorem row_excess (m : Nat) : (m + 1) / 2 - m / 2 = m % 2 := by
  omega

/-- Integer division of a cutoff by two before reading a row halves its length. -/
theorem half_row (N n : Nat) : N / 2 / n = N / n / 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2 n]

/-- Read the least significant bit and repeat on the smaller row. -/
def unpack : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, m => m % 2 + 2 * unpack j (m / 2)

/-- A finite collection of row excesses suffices to reconstruct the length. -/
theorem unpack_eq (j m : Nat) (h : m < 2 ^ j) : unpack j m = m := by
  induction j generalizing m with
  | zero =>
    have hm : m = 0 := by
      rw [Nat.pow_zero] at h
      omega
    rw [unpack, hm]
  | succ j ih =>
    rw [Nat.pow_succ] at h
    have hs : m / 2 < 2 ^ j := by omega
    rw [unpack, ih _ hs]
    omega

end Sieve.MeanSquare
