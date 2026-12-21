import LatticeFiltration.Sieve.Walker

/-!
The cubic row t³ + t + 1 gives exactly three complete all-ones runs.
The proof separates its two factors after adding one and rules out
a large first factor by considering the second modulo eight.
-/

namespace Sieve.Cubic
open Sieve.Walker

def row (t : Nat) := t*t*t+t+1

private theorem divisor (a d : Nat) (h : a ∣ 2^d) :
    ∃ k : Nat, a = 2^k := by
  induction d generalizing a with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ d ih =>
    by_cases even : a % 2 = 0
    · have eq : a = 2*(a/2) := by omega
      rw [eq, Nat.pow_succ, Nat.mul_comm _ 2] at h
      obtain ⟨k, hk⟩ := ih (a/2) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
      exact ⟨k+1, by rw [eq, hk, Nat.pow_succ, Nat.mul_comm 2]⟩
    · have cop : Nat.Coprime 2 a := by
        unfold Nat.Coprime
        rw [Nat.gcd_rec, show a % 2 = 1 by omega]
        decide
      exact ⟨0, (cop.symm.pow_right _).eq_one_of_dvd h⟩

private theorem divisor_cases (a d : Nat) (h : a ∣ 2^d) :
    a = 1 ∨ a = 2 ∨ a = 4 ∨ 8 ∣ a := by
  obtain ⟨k, rfl⟩ := divisor a d h
  rcases k with _ | _ | _ | k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (Nat.pow_dvd_pow 2 (show 3 ≤ k+3 by omega))))

private theorem factor (t : Nat) : row t + 1 = (t+1) * (t*t-t+2) := by
  have := Nat.sub_add_cancel (Nat.le_mul_self t)
  unfold row
  grind

/-- If 8 divides t+1 then t is at least 7. The second factor is
(t-2)(t+1)+4, larger than 4 but congruent to 4 modulo 8. This
contradicts the four possibilities for a divisor of a power of two. -/
private theorem small_first (t d : Nat) (h : row t + 1 = 2^d) :
    t = 0 ∨ t = 1 ∨ t = 3 := by
  rw [factor] at h
  have left : t+1 ∣ 2^d := h ▸ Nat.dvd_mul_right _ _
  have right : t*t-t+2 ∣ 2^d := h ▸ Nat.dvd_mul_left _ _
  rcases divisor_cases _ _ left with h₀ | h₁ | h₂ | big
  · omega
  · omega
  · omega
  · have size : 7 ≤ t := by omega
    have form : t*t-t+2 = (t-2)*(t+1)+4 := by
      have sub_two := Nat.sub_add_cancel (show 2 ≤ t by omega)
      have sub_t := Nat.sub_add_cancel (Nat.le_mul_self t)
      grind
    have large : 0 < (t-2)*(t+1) := Nat.mul_pos (by omega) (by omega)
    have multiple := Nat.dvd_trans big (Nat.dvd_mul_left (t+1) (t-2))
    have options := divisor_cases _ _ right
    omega

/-- The natural-number solutions include the singleton row at t = 0. -/
theorem row_iff (t d : Nat) :
    row t = 2^d - 1 ↔
      (t = 0 ∧ d = 1) ∨ (t = 1 ∧ d = 2) ∨ (t = 3 ∧ d = 5) := by
  constructor
  · intro h
    have := Nat.two_pow_pos d
    have eq : row t + 1 = 2^d := by omega
    have exp (k : Nat) (hk : row t + 1 = 2^k) : d = k :=
      (Nat.pow_right_inj (by decide : 1 < 2)).mp (eq.symm.trans hk)
    rcases small_first t d eq with rfl | rfl | rfl
    · exact .inl ⟨rfl, exp 1 (by decide)⟩
    · exact .inr (.inl ⟨rfl, exp 2 (by decide)⟩)
    · exact .inr (.inr ⟨rfl, exp 5 (by decide)⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

/-- At each live graph size the two report probabilities use the
positive denominator L for that size. The final row must disappear. -/
theorem probability_iff (L : Nat → Nat) (t d n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    rootRun L d (n * row t) n ↔
      (t = 0 ∧ d = 1) ∨ (t = 1 ∧ d = 2) ∨ (t = 3 ∧ d = 5) := by
  rw [probability_run_iff L d _ n hn ho hL, Nat.mul_div_cancel_left _ (by omega : 0 < n)]
  exact row_iff t d

end Sieve.Cubic
