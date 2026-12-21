import LatticeFiltration.Sieve.Seven

/-! # Descent for the Ramanujan–Nagell equation

The integral form a² + ab + 2b² is the norm of a + bθ for θ² = θ − 2.
When a + b is odd and the norm is even, division by θ is integral and
preserves the odd-sum condition. This proves the required representation
directly by induction on the exponent of two.
-/

namespace Sieve.Nagell

private theorem square_nonneg (z : Int) : 0 ≤ z*z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem unit_norm (a b : Int) (h : a*a + a*b + 2*b*b = 1) :
    b = 0 ∧ (a = 1 ∨ a = -1) := by
  have he : (2*a+b)*(2*a+b) + 7*(b*b) = 4 := by grind
  have h₁ := square_nonneg (2*a+b)
  have h₂ := square_nonneg b
  have hb : b*b = 0 := by omega
  have hb₀ : b = 0 := (Int.mul_eq_zero.mp hb).elim id id
  subst b
  have hroot : (a-1)*(a+1) = 0 := by grind
  have := Int.mul_eq_zero.mp hroot
  omega

private theorem norm_descent (m : Nat) (a b : Int) (hodd : (a+b) % 2 = 1)
    (hn : a*a + a*b + 2*b*b = 2^m) :
    (a = (P m).1 ∧ b = (P m).2) ∨ (a = -(P m).1 ∧ b = -(P m).2) := by
  induction m generalizing a b with
  | zero =>
    rw [Int.pow_zero] at hn
    obtain ⟨hb, ha⟩ := unit_norm a b hn
    simp only [P]
    omega
  | succ m ih =>
    rw [Int.pow_succ] at hn
    have hm : (a*(a+b)+2*(b*b)) % 2 = 0 := by
      have he : a*(a+b)+2*(b*b) = 2^m*2 := by grind
      omega
    rw [Int.add_emod, Int.mul_emod, hodd, Int.mul_emod 2] at hm
    have ha : a % 2 = 0 := by omega
    let u := -(a / 2)
    let v := b - u
    have hu : a = -2*u := by unfold u; omega
    have hv : b = v + u := by unfold v; omega
    have ho : (v+u) % 2 = 1 := by omega
    have hh : v*v + v*u + 2*u*u = 2^m := by
      have he : 2*(v*v + v*u + 2*u*u) = a*a + a*b + 2*b*b := by
        rw [hu, hv]
        grind
      omega
    have h := ih v u ho hh
    simp only [P_succ]
    omega

/-- A natural solution of 2^(m+2) = y² + 7 forces the θ coefficient
of θ^m to be a unit in the integers. -/
theorem pair_descent (y m : Nat) (he : 2^(m+2) = y*y + 7) :
    (P m).2 = 1 ∨ (P m).2 = -1 := by
  have h := congrArg Int.ofNat he
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow, Int.natCast_add, Int.natCast_mul] at h
  change (2 : Int)^(m+2) = (y : Int)*y + 7 at h
  rw [Int.pow_add] at h
  have hodd : (y : Int) % 2 = 1 := by
    have hm : ((y : Int)*y) % 2 = 1 := by omega
    rw [Int.mul_emod] at hm
    by_cases h0 : (y : Int) % 2 = 0
    · rw [h0] at hm
      omega
    omega
  obtain ⟨x, hx, hsq⟩ : ∃ x : Int, x % 4 = 1 ∧ x*x = (y : Int)*y := by
    by_cases hy : (y : Int) % 4 = 1
    · exact ⟨y, hy, rfl⟩
    exact ⟨-(y : Int), by omega, Int.neg_mul_neg _ _⟩
  let a := (x-1)/2
  have ha : x = 2*a+1 := by unfold a; omega
  have ho : (a+1) % 2 = 1 := by unfold a; omega
  have hn : a*a + a*1 + 2*1*1 = (2 : Int)^m := by
    have heq : 4*(a*a + a*1 + 2*1*1) = x*x+7 := by
      rw [ha]
      grind
    omega
  have hpair := norm_descent m a 1 ho hn
  omega

end Sieve.Nagell
