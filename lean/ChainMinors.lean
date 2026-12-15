import Std

/-! CLXVII. Integer valuation budgets for one nonzero minor.
The cycle optimum and the Smith valuations are inputs to this file. -/
namespace ChainMinors

/-- At one prime, b and u are fixed and optimal signed step exponents.
t, a, d, v are the valuations of the term content, sum content,
determinantal divisor and chosen minor. -/
theorem split (b u t a d v r : Int) :
    r*b + v = r*(b-u) + r*(u+t) + r*(a-t) + (d-r*a) + (v-d) := by
  simp only [Int.mul_sub, Int.mul_add]
  omega

theorem sharp {b u t a d v r : Int} (hr : 0 < r)
    (hbase : u ≤ b) (hterm : 0 ≤ u+t) (hadd : t ≤ a)
    (hdiv : r*a ≤ d) (hminor : d ≤ v) :
    0 ≤ r*b + v ∧
    (r*b + v = 0 ↔ b = u ∧ u+t = 0 ∧ a = t ∧ d = r*a ∧ v = d) := by
  have hb := Int.mul_nonneg (Int.le_of_lt hr) (Int.sub_nonneg.mpr hbase)
  have ht := Int.mul_nonneg (Int.le_of_lt hr) hterm
  have ha := Int.mul_nonneg (Int.le_of_lt hr) (Int.sub_nonneg.mpr hadd)
  have hx := split b u t a d v r
  constructor
  · omega
  constructor
  · intro hz
    have pb : b = u := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_pos hr (show 0 < b-u by omega)
      omega
    have pt : u+t = 0 := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_pos hr (show 0 < u+t by omega)
      omega
    have pa : a = t := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_pos hr (show 0 < a-t by omega)
      omega
    omega
  · rintro ⟨rfl, ht0, rfl, rfl, rfl⟩
    rw [← Int.mul_add]
    simp [ht0]

/-- Every two-row minor of an integer matrix with content divisible
by g is divisible by g². This does not require full rank. -/
theorem minor_two {g x y z w : Int}
    (hx : g ∣ x) (hy : g ∣ y) (hz : g ∣ z) (hw : g ∣ w) :
    g^2 ∣ x*w-y*z := by
  rw [Int.pow_succ, Int.pow_one]
  exact Int.dvd_sub (Int.mul_dvd_mul hx hw) (Int.mul_dvd_mul hy hz)

end ChainMinors
