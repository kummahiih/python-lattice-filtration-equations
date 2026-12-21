import Std.Tactic

/-!
CXCVI: finite energy and phase models. These do not assert Mellin
Plancherel, an asymptotic window count or any statement about zeta zeros.
-/
namespace Sieve.CriticalScale

/-- Direct enumeration of eligible positive cofactors in 1,...,n. -/
def eventCount (step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => eventCount step n + if step ∣ n+1 then 1 else 0

theorem eventCount_eq (step n : Nat) :
    eventCount step n = n / step := by
  induction n with
  | zero => simp [eventCount]
  | succ n ih =>
    rw [eventCount, ih, Nat.succ_div]

/-- Count a complete dyadic cycle of depth d at level j. Each nonzero
signed jump has square one, and events occur at multiples of 2^j. -/
def periodEnergy (d j : Nat) : Nat := eventCount (2^j) (2^d)

theorem periodEnergy_eq (d j : Nat) (h : j ≤ d) :
    periodEnergy d j = 2^(d-j) := by
  rw [periodEnergy, eventCount_eq]
  calc
    2^d / 2^j = (2^(d-j)*2^j) / 2^j := by
      rw [← Nat.pow_add, show d-j+j=d by omega]
    _ = 2^(d-j) := Nat.mul_div_cancel _ (Nat.two_pow_pos _)

/-- Observable squared jump count halves exactly inside a full cycle. -/
theorem periodEnergy_halves (d j : Nat) (h : j < d) :
    periodEnergy d j = 2 * periodEnergy d (j+1) := by
  rw [periodEnergy_eq d j (by omega), periodEnergy_eq d (j+1) (by omega)]
  have he : d-j = d-(j+1)+1 := by omega
  rw [he, Nat.pow_succ, Nat.mul_comm]

/-- A nonzero event energy is the same for opposite jump signs. -/
theorem jump_sign_energy (a : Int) (h : a = 1 ∨ a = -1) : a^2 = 1 := by
  rcases h with rfl | rfl <;> decide

/-- Probability-preserving refinement, in cleared integer units.
The normalized Haar/Walsh butterfly divides its output by sqrt(2). -/
theorem butterfly_energy (a b : Int) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by grind

/-- A balanced split is exactly the zero contrast; its total mass
does not by itself determine the contrast. -/
theorem contrast_zero_iff (a b : Int) : (a-b)^2 = 0 ↔ a=b := by
  rw [show (a-b)^2 = (a-b)*(a-b) by grind, Int.mul_eq_zero]
  omega

/-- Two-factor Binet/Cauchy defect. Product preservation alone
does not identify the two vectors. -/
theorem factor_defect (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 = (a*d-b*c)^2 := by grind

/-- The nonnegative amplitude for a given mass is unique (finite
rational square model, only when such a rational root exists). -/
theorem positive_amplitude_unique (a b : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*a = b*b) : a=b := by
  have hz : (a-b)*(a+b) = 0 := by grind
  rw [Rat.mul_eq_zero] at hz
  rcases hz with h₁ | h₂ <;> grind

/-- A three-coefficient dyadic polynomial is zero at negative ratios
of magnitudes 2/3 and 3/4. It has positive integer coefficients,
and both zero moduli differ from the energy-matching 1/sqrt(2).
This is algebra, not a proof of complex analytic nonvanishing. -/
def scalePolynomial (z : Rat) : Rat := 6 + 17*z + 12*z^2

theorem scalePolynomial_factor (z : Rat) :
    scalePolynomial z = (3+4*z)*(2+3*z) := by
  unfold scalePolynomial
  grind

theorem off_balance_polynomial :
    scalePolynomial (-2/3) = 0 ∧ scalePolynomial (-3/4) = 0 ∧
    2*((-2/3 : Rat)^2) ≠ 1 ∧ 2*((-3/4 : Rat)^2) ≠ 1 := by decide +kernel

/-- The four consecutive unit cells have a common alternating
finite-difference annihilator for every dyadic floor. -/
theorem four_cell_floor (j : Nat) :
    3 / 2^j + 0 / 2^j = 2 / 2^j + 1 / 2^j := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      have hp : 0 < 2^k := Nat.two_pow_pos k
      have h : 3 < 2^(k+1+1) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [Nat.div_eq_of_lt h, Nat.div_eq_of_lt (by omega : 0 < 2^(k+1+1)),
          Nat.div_eq_of_lt (by omega : 2 < 2^(k+1+1)),
          Nat.div_eq_of_lt (by omega : 1 < 2^(k+1+1))]

/-- The same annihilator for the dyadic binary readings. The step
target (0,1,1,1) fails it, independently of any analytic argument. -/
theorem four_cell_bit (j : Nat) :
    (3 / 2^j % 2) + (0 / 2^j % 2) =
      (2 / 2^j % 2) + (1 / 2^j % 2) := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      have hp : 0 < 2^k := Nat.two_pow_pos k
      have h : 3 < 2^(k+1+1) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [Nat.div_eq_of_lt h, Nat.div_eq_of_lt (by omega : 0 < 2^(k+1+1)),
          Nat.div_eq_of_lt (by omega : 2 < 2^(k+1+1)),
          Nat.div_eq_of_lt (by omega : 1 < 2^(k+1+1))]

theorem four_cell_target : ¬ ((1 : Nat) + 0 = 1 + 1) := by decide

end Sieve.CriticalScale
