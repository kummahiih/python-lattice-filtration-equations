import Std

/-! CLXIV. The two possible relative indices for a planar canonical line.
Use the squared covolume comparison, so the proof needs no square root.
Metric data can be cleared to a common positive integer denominator. -/
namespace OnePrimeFlags

/-- At the first two indices above the strict threshold, the line
multiplicity is one. Here n is the first index and n ≥ 2. -/
theorem multiplicity (n m k a D : Nat) (hn : 2 ≤ n) (hm : m ≤ n + 1)
    (hk : 0 < k) (floor : (n-1)^2 * D ≤ a)
    (strict : k^4 * a < m^2 * D) : k = 1 := by
  apply Classical.byContradiction
  intro h
  have large : 2 ≤ k := by omega
  have bound : m ≤ 4 * (n-1) := by omega
  have hpow : 2^4 ≤ k^4 := Nat.pow_le_pow_left large 4
  have impossible : m^2 * D ≤ k^4 * a := by
    calc
      _ ≤ (4*(n-1))^2 * D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)
      _ = 2^4 * ((n-1)^2 * D) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul hpow floor
  exact Nat.not_lt_of_le impossible strict

/-- A local constraint automatically holds for an index prime to p. -/
theorem backup (p n : Nat) (hp : 1 < p) (ok : Nat → Prop)
    (unit : ∀ m, ¬ p ∣ m → ok m) (bad : ¬ ok n) : ok (n+1) := by
  apply unit
  intro h
  have hn : p ∣ n := by
    apply Classical.byContradiction
    intro h'
    exact bad (unit n h')
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub h hn
  have := Nat.le_of_dvd (by decide : 0 < 1) hone
  omega

/-- Conditional minimization. A multiplicity-one candidate at either
index is represented by its canonical congruence lattice. -/
theorem repair (p n : Nat) (hp : 1 < p) (ok possible : Nat → Prop)
    (unit : ∀ m, ¬ p ∣ m → ok m)
    (lower : ∀ m, possible m → n ≤ m)
    (first : possible n → ok n)
    (lift : ∀ m, n ≤ m → ok m → possible m) :
    ∃ m, (m = n ∨ m = n+1) ∧ possible m ∧ ∀ j, possible j → m ≤ j := by
  by_cases h : ok n
  · exact ⟨n, Or.inl rfl, lift n (Nat.le_refl _) h, lower⟩
  · refine ⟨n+1, Or.inr rfl, lift _ (by omega) (backup p n hp ok unit h), ?_⟩
    intro j hj
    have := lower j hj
    have hne : j ≠ n := by
      intro he
      subst j
      exact h (first hj)
    omega

end OnePrimeFlags
