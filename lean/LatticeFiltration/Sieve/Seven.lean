import Std

/-! # The 7-adic step of the Ramanujan–Nagell theorem

We track powers of θ, where θ² = θ − 2, by their two integer coefficients.
The proof is adapted from T. Nagell, Arkiv för Matematik 4 (1960), 185–187,
doi:10.1007/BF02592006. The recurrence lets us lift the three root classes
without a binomial coefficient estimate or a ring of algebraic integers.
-/

namespace Sieve.Nagell

/-- Coefficients of θᵏ, starting with 1. -/
def P : Nat → Int × Int
  | 0 => (1, 0)
  | k+1 => (-2*(P k).2, (P k).1 + (P k).2)

theorem P_succ (k : Nat) : P (k+1) = (-2*(P k).2, (P k).1 + (P k).2) := by
  rw [P]

/-- The product formula in the basis 1, θ. -/
theorem pair_add (j m : Nat) :
    P (j + m) = ((P j).1*(P m).1 - 2*(P j).2*(P m).2,
      (P j).1*(P m).2 + (P j).2*(P m).1 + (P j).2*(P m).2) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.add_succ, P_succ, ih, P_succ]
    apply Prod.ext <;> simp only <;> grind

private def pairs : Nat → Int
  | 0 => 0
  | n+1 => pairs n + n

/-- The first three terms of the power of 1 + q(a+bθ), with an
integral remainder. Here pairs n counts the unordered pairs of indices. -/
private theorem expansion (m : Nat) (q a b : Int) (hp : P m = (1+q*a, q*b)) (n : Nat) :
    ∃ u v : Int, P (m*n) =
      (1 + q*n*a + q*q*pairs n*(a*a-2*b*b) + q*q*q*u,
        q*n*b + q*q*pairs n*(2*a*b+b*b) + q*q*q*v) := by
  induction n with
  | zero => exact ⟨0, 0, by simp [P, pairs]⟩
  | succ n ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨u + pairs n*((a*a-2*b*b)*a - 2*(2*a*b+b*b)*b) + q*(u*a-2*v*b),
      v + pairs n*((a*a-2*b*b)*b + (2*a*b+b*b)*(a+b)) + q*(u*b+v*(a+b)), ?_⟩
    rw [Nat.mul_succ, pair_add, h, hp, pairs, Int.natCast_succ]
    apply Prod.ext <;> simp only <;> grind

/-- P₆ − 1 has coefficients (1,5), and its square has coefficients
(−49,35). Raising to the seventh power lifts this first-order term. -/
private theorem power_lift (k : Nat) :
    ∃ a b : Int, P (6 * 7^k) = (1 + (7 : Int)^k * (1 + 7*a), (7 : Int)^k * (5 + 7*b)) := by
  induction k with
  | zero => exact ⟨0, 0, by decide⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨28730, 16370, by decide⟩
    | succ k =>
      obtain ⟨a,b,h⟩ := ih
      let x := 1 + 7*a
      let y := 5 + 7*b
      let q := (7 : Int)^k
      obtain ⟨u,v,e⟩ := expansion _ _ x y h 7
      have e7 : pairs 7 = 21 := by decide
      rw [e7, Int.pow_succ] at e
      refine ⟨a + 3*q*(x*x-2*y*y) + q*q*u,
        b + 3*q*(2*x*y+y*y) + q*q*v, ?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, e, Int.pow_succ, Int.pow_succ]
      change (1 + q*7*7*x + q*7*(q*7)*21*(x*x-2*y*y) + q*7*(q*7)*(q*7)*u,
        q*7*7*y + q*7*(q*7)*21*(2*x*y+y*y) + q*7*(q*7)*(q*7)*v) = _
      unfold x y q
      apply Prod.ext <;> simp only <;> grind

/-- The two coordinates of θ^(6·7^k·t) modulo 7^(k+1), expressed by
integer witnesses. The product of two multiples of (1,5) vanishes mod 7. -/
theorem pair_lift (k t : Nat) :
    ∃ a b : Int, P (6 * 7^k * t) =
      (1 + (7 : Int)^k * (t + 7*a), (7 : Int)^k * (5*t + 7*b)) := by
  obtain ⟨a,b,h⟩ := power_lift k
  induction t with
  | zero => exact ⟨0, 0, by simp [P]⟩
  | succ t ih =>
    obtain ⟨u,v,e⟩ := ih
    refine ⟨u+a+7^k*(-7*t + u+t*a+7*u*a-10*t*b-10*v-14*v*b),
      v+b+7^k*(5*t+6*t*b+5*u+7*u*b+5*t*a+6*v+7*v*a+7*v*b), ?_⟩
    rw [Nat.mul_succ, pair_add, e, h, Int.natCast_succ]
    apply Prod.ext <;> simp only <;> grind

/-- Each of the three admissible odd residue classes modulo six has
one solution. Lifting forces its distance from the displayed solution
to be divisible by every power of seven. -/
theorem classify (m : Nat) (hm : m ≥ 3) (ho : m % 2 = 1) (he : (P m).2 = -1) :
    m = 3 ∨ m = 5 ∨ m = 13 := by
  have hn : m ≠ 7 := by
    intro h
    subst m
    exact (by decide : (P 7).2 ≠ -1) he
  obtain ⟨j, h, hj, hmj⟩ :
      ∃ j h : Nat, (j = 3 ∨ j = 5 ∨ j = 13) ∧ m = j + 6*h := by
    rcases (show m % 6 = 3 ∨ m % 6 = 5 ∨ m % 6 = 1 by omega) with hc | hc | hc
    · exact ⟨3, m / 6, by omega⟩
    · exact ⟨5, m / 6, by omega⟩
    · exact ⟨13, m / 6 - 2, by omega⟩
  have hv : (P j).2 = -1 ∧ ((P j).1 = -2 ∨ (P j).1 = 6 ∨ (P j).1 = -90) := by
    rcases hj with rfl | rfl | rfl <;> decide
  obtain ⟨hs, hc⟩ := hv
  have hdiv (k : Nat) : 7^k ∣ h := by
    induction k with
    | zero => exact Nat.one_dvd _
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨a, b, hab⟩ := pair_lift k t
      have hh := he
      rw [hmj, ht, ← Nat.mul_assoc 6, pair_add, hab, hs] at hh
      simp only at hh
      have hz : (7 : Int)^k * ((5*(P j).1-6)*t + 7*((P j).1*b-a-b)) = 0 := by
        grind
      have hu := (Int.mul_eq_zero.mp hz).resolve_left (Int.pow_ne_zero (by decide))
      have ht7 : 7 ∣ t := by
        rcases hc with h0 | h0 | h0 <;> rw [h0] at hu <;> omega
      obtain ⟨u, htu⟩ := ht7
      exact ⟨u, by rw [ht, htu, Nat.pow_succ, Nat.mul_assoc]⟩
  have hh : h = 0 := by
    by_cases hpos : 0 < h
    · have hle := Nat.le_of_dvd hpos (hdiv h)
      have hlt : h < 7^h := Nat.lt_pow_self (by decide)
      omega
    omega
  omega

end Sieve.Nagell
