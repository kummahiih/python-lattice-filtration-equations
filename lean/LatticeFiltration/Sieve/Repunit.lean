import LatticeFiltration.Sieve.Walker
import LatticeFiltration.Sieve.Nagell

/-!
Three terms in base t versus a complete binary run. The final results
apply the proof in Nagell.lean. An independent finite check and
the five witnesses also work without that classification.
-/
namespace Sieve.Repunit

/-- Polynomial interpretation including the degenerate bases 0 and 1. -/
def value (t : Nat) : Nat := t*t + t + 1

/-- Classical classification in the variables x and n. -/
def RamanujanNagell : Prop :=
  ∀ x n : Nat, x^2 + 7 = 2^n →
    (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
    (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15)

/-- All candidate pairs of base and run length. -/
def Listed (t d : Nat) : Prop :=
  (t = 0 ∧ d = 1) ∨ (t = 1 ∧ d = 2) ∨ (t = 2 ∧ d = 3) ∨
  (t = 5 ∧ d = 5) ∨ (t = 90 ∧ d = 13)

/-- Completing the square works even for d = 0 because 2^d is positive. -/
theorem square_iff (t d : Nat) :
    t*t + t + 1 = 2^d - 1 ↔ (2*t+1)^2 + 7 = 2^(d+2) := by
  have he : (2*t+1)^2 + 7 = 4*(t*t+t+1) + 4 := by grind
  rw [he, Nat.pow_add, show 2^2 = (4 : Nat) by decide]
  have := Nat.two_pow_pos d
  omega

theorem listed_value (t d : Nat) (h : Listed t d) : value t = 2^d - 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem classification (rn : RamanujanNagell) (t d : Nat) :
    value t = 2^d - 1 ↔ Listed t d := by
  refine ⟨fun h => ?_, listed_value t d⟩
  have cases := rn (2*t+1) (d+2) ((square_iff t d).mp h)
  unfold Listed
  omega

/-- Check only the exponent. Each radicand has at most one natural root. -/
private def squareCandidate (d : Nat) : Bool :=
  let n := 2^(d+2) - 7
  decide (0 < d ∧ n.sqrt * n.sqrt = n)

private theorem square_list :
    (List.range 257).filter squareCandidate = [1,2,3,5,13] := by
  decide +kernel

private theorem root_of_square (x : Nat) : Nat.sqrt (x*x) = x := by
  have lo := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (x*x))
  have hi := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (x*x))
  omega

/-- This finite result places no upper bound on the candidate base. -/
theorem classification_256 (t d : Nat) (hd : d ≤ 256) :
    value t = 2^d - 1 ↔ Listed t d := by
  refine ⟨fun h => ?_, listed_value t d⟩
  have pos : 0 < d := by
    by_cases hz : d = 0
    · subst d
      unfold value at h
      simp at h
    · omega
  have hs := (square_iff t d).mp h
  rw [Nat.pow_two] at hs
  have result : squareCandidate d = true := by
    have eq : 2^(d+2) - 7 = (2*t+1)*(2*t+1) := by omega
    simp [squareCandidate, eq, root_of_square, pos]
  have mem := List.mem_filter.mpr ⟨List.mem_range.mpr (show d < 257 by omega), result⟩
  rw [square_list] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold Listed
  have hroot : Nat.sqrt (2^(d+2) - 7) = 2*t+1 := by
    rw [← hs, Nat.add_sub_cancel, root_of_square]
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · have : 1 = 2*t+1 := by rw [← hroot]; decide +kernel
    omega
  · have : 3 = 2*t+1 := by rw [← hroot]; decide +kernel
    omega
  · have : 5 = 2*t+1 := by rw [← hroot]; decide +kernel
    omega
  · have : 11 = 2*t+1 := by rw [← hroot]; decide +kernel
    omega
  · have : 181 = 2*t+1 := by rw [← hroot]; decide +kernel
    omega

/-- Primality expressed by positive integer factorizations. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, p = a*b → a = 1 ∨ b = 1

/-- A composite below 91² has a nontrivial divisor at most 90. -/
private theorem trial_prime (p : Nat) (lo : 2 ≤ p) (hi : p < 91*91)
    (test : (List.range 91).all (fun k => decide (k ≤ 1 ∨ p < k*k ∨ p % k ≠ 0)) = true) :
    Prime p := by
  have excluded (k : Nat) (hk : k ∣ p) (hk' : 2 ≤ k) (sq : k*k ≤ p) : False := by
    have small : k < 91 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt sq hi)
    have h := of_decide_eq_true (List.all_eq_true.mp test k (List.mem_range.mpr small))
    have := Nat.mod_eq_zero_of_dvd hk
    omega
  refine ⟨lo, fun a b he => ?_⟩
  have h₀ : a ≠ 0 ∧ b ≠ 0 := by
    constructor
    · rintro rfl
      simp at he
      omega
    · rintro rfl
      simp at he
      omega
  by_cases ha : a = 1
  · exact Or.inl ha
  by_cases hb : b = 1
  · exact Or.inr hb
  exfalso
  rcases Nat.le_total a b with hab | hba
  · exact excluded a ⟨b,he⟩ (by omega) (by rw [he]; exact Nat.mul_le_mul_left a hab)
  · exact excluded b ⟨a,by rw [Nat.mul_comm]; exact he⟩ (by omega)
      (by rw [he]; exact Nat.mul_le_mul_right b hba)

/-- Divisor tests for the four nontrivial values use kernel computation. -/
theorem prime_values : Prime 3 ∧ Prime 7 ∧ Prime 31 ∧ Prime 8191 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply trial_prime <;> decide +kernel

/-- Equivalent conditions on the full run throughout the entire row plateau. -/
theorem run_iff (L : Nat → Nat) (t d n s : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hs : s < n) (hL : ∀ M, n ≤ M → 0 < L M) :
    Walker.rootRun L d (n * value t + s) n ↔ value t = 2^d - 1 := by
  rw [Walker.probability_run_iff L d _ n hn ho hL, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hs, Nat.add_zero]

/-- Every listed pair gives both the probability and integer versions
of the complete run for each eligible odd arrival and each remainder. -/
theorem listed_run (L : Nat → Nat) (t d n s : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hs : s < n) (hL : ∀ M, n ≤ M → 0 < L M)
    (h : Listed t d) :
    Walker.rootRun L d (n * value t + s) n ∧ Walker.completeRun d (n * value t + s) n := by
  rw [run_iff L t d n s hn ho hs hL, Walker.walker_iff_mersenne d _ n hn ho,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]
  exact ⟨listed_value t d h, listed_value t d h⟩

/-- The non-prime value 1 is the only exclusion. -/
def PrimeListed (t d : Nat) : Prop :=
  (t = 1 ∧ d = 2) ∨ (t = 2 ∧ d = 3) ∨ (t = 5 ∧ d = 5) ∨ (t = 90 ∧ d = 13)

theorem prime_classification (rn : RamanujanNagell) (t d : Nat) :
    (Prime (value t) ∧ value t = 2^d - 1) ↔ PrimeListed t d := by
  rw [classification rn]
  constructor
  · rintro ⟨hp,h⟩
    have ne : t ≠ 0 := by
      intro ht
      subst t
      have : 2 ≤ 1 := hp.1
      omega
    unfold Listed at h
    unfold PrimeListed
    omega
  · intro h
    have listed : Listed t d := Or.inr h
    obtain ⟨h₃, h₇, h₃₁, h₈⟩ := prime_values
    refine ⟨?_, listed⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₃
    · exact h₇
    · exact h₃₁
    · exact h₈

/-- The unrestricted probability result uses the proved theorem. -/
theorem all_runs (L : Nat → Nat) (t d n s : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hs : s < n) (hL : ∀ M, n ≤ M → 0 < L M) :
    Walker.rootRun L d (n * value t + s) n ↔ Listed t d := by
  rw [run_iff L t d n s hn ho hs hL, classification Nagell.ramanujan_nagell]

/-- Every prime output which also completes a run, in both directions. -/
theorem all_primes (t d : Nat) :
    (Prime (value t) ∧ value t = 2^d - 1) ↔ PrimeListed t d := by
  exact prime_classification Nagell.ramanujan_nagell t d

end Sieve.Repunit
