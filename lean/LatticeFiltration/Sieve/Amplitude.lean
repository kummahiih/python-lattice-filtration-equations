import Std.Tactic

/-! Finite integer certificates for the two length-three filters.
The complex Hilbert space, logarithmic Euler product and analytic estimates
are arguments in the accompanying chapter. -/

namespace Sieve.Amplitude

/-- An integral row killing constants and a linear ramp is a multiple of
    the second difference. The offset of the ramp is immaterial. -/
theorem second_difference (x y z : Int) :
    (x + y + z = 0 ∧ x + 2 * y + 3 * z = 0) ↔
      (y = -2 * x ∧ z = x) := by
  omega

/-- Quadratic form for three successive translates of equal norm.
    Entries on the diagonal, first and second off-diagonal are a, b, c. -/
def gram (a b c x y z : Int) : Int :=
  (x*x + y*y + z*z)*a + (2*(x*y + y*z))*b + (2*x*z)*c

/-- The modulation (1, -1, 1) turns the second difference into (1, 2, 1).
    Testing positivity on that single row gives the 3, 4, 1 inequality. -/
theorem three_four_one {a b c : Int} (h : 0 ≤ gram a b c 1 2 1) :
    0 ≤ 3*a + 4*b + c := by
  change 0 ≤ 6*a + 8*b + 2*c at h
  omega

/-- An integer version of the order comparison at a putative zero.
    The main scale L is positive and the sum of errors is smaller. -/
theorem incompatible {a b c L e : Int}
    (h : 0 ≤ gram a b c 1 2 1)
    (diag : a ≤ L + e) (first : b ≤ -L + e) (second : c ≤ e)
    (small : 8 * e < L) : False := by
  have := three_four_one h
  omega

/-- Integral units of one millionth, with the derivative already scaled
    by the radius. The analytic input bounds are separate hypotheses. -/
theorem disk_margin {center remainder slope : Nat}
    (hc : center ≤ 30) (hr : remainder ≤ 31) (hs : 150 ≤ slope) :
    center + remainder < slope := by
  omega

end Sieve.Amplitude
