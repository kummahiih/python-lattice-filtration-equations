import LatticeFiltration.Sieve.Descent

/-! # The Ramanujan–Nagell theorem over the natural numbers

For odd exponents, the square root calculation leaves a sign ambiguity.
Two steps of the coefficient recurrence fix the pair (2,3) modulo four.
For even exponents, the gap between consecutive squares gives a bound.
-/

namespace Sieve.Nagell

private theorem odd_pair (k : Nat) :
    (P (3 + 2*k)).1 % 4 = 2 ∧ (P (3 + 2*k)).2 % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 + 2*(k+1) = (3 + 2*k) + 1 + 1 by omega, P_succ, P_succ]
    simp only
    omega

/-- At odd indices from three on, the second coefficient cannot be +1. -/
theorem pair_sign (m : Nat) (hm : m ≥ 3) (ho : m % 2 = 1)
    (he : (P m).2 = 1 ∨ (P m).2 = -1) : (P m).2 = -1 := by
  have h := (odd_pair ((m-3)/2)).2
  rw [show 3 + 2*((m-3)/2) = m by omega] at h
  omega

private theorem even_exponent (x n : Nat) (he : x*x + 7 = 2^n)
    (hn : 3 ≤ n) (ho : n % 2 = 0) : n = 4 := by
  have hs : x*x + 7 = 2^(n/2) * 2^(n/2) := by
    rw [← Nat.pow_add, show n/2 + n/2 = n by omega, he]
  have hlt : x < 2^(n/2) := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_self_le_mul_self h
    omega
  have hgap := Nat.mul_self_le_mul_self (show x+1 ≤ 2^(n/2) by omega)
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hgap
  have hsmall := Nat.mul_self_le_mul_self (show x ≤ 3 by omega)
  have hbound : 2^n ≤ 2^4 := by omega
  have : n ≤ 4 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_lt_pow_right (a := 2) (by decide) h
    omega
  omega

/-- All solutions over the natural numbers, with no bound on the exponent.
The five displayed pairs can each be checked by direct substitution. -/
theorem ramanujan_nagell (x n : Nat) (he : x^2 + 7 = 2^n) :
    (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
    (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15) := by
  rw [Nat.pow_two] at he
  have recover (r : Nat) (hr : r*r+7 = 2^n) : x = r :=
    Nat.mul_self_inj.mp (Nat.add_right_cancel (he.trans hr.symm))
  have hn : n ≥ 3 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n ≤ 2 by omega)
    omega
  by_cases even : n % 2 = 0
  · have := even_exponent x n he hn even
    subst n
    exact .inr (.inl ⟨recover 3 (by decide), rfl⟩)
  by_cases small : n = 3
  · subst n
    exact .inl ⟨recover 1 (by decide), rfl⟩
  have hge : n-2 ≥ 3 := by omega
  have hodd : (n-2) % 2 = 1 := by omega
  have hpow : 2^(n-2+2) = x*x+7 := by
    rw [show n-2+2 = n by omega, he]
  have hminus := pair_sign (n-2) hge hodd (pair_descent x (n-2) hpow)
  have hc := classify (n-2) hge hodd hminus
  have hvals : n = 5 ∨ n = 7 ∨ n = 15 := by omega
  rcases hvals with rfl | rfl | rfl
  · exact .inr (.inr (.inl ⟨recover 5 (by decide), rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨recover 11 (by decide), rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨recover 181 (by decide), rfl⟩)))

end Sieve.Nagell
