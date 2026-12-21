import LatticeFiltration.DiscardRoots
import LatticeFiltration.FiltrationWords
import LatticeFiltration.LocalExpressions
import LatticeFiltration.RoundedRoots

/-!
CCIII. Direct threshold bits can violate majority closure. For any
nonempty table, a chain of step labels encodes all its rows.
-/
namespace LatticeFiltration.CountEquations

open RoundedRoots LocalExpressions

inductive Axis where
  | a | b | c

def bits (a b c : Nat) : Axis × Nat → Bool
  | (.a, k) => decide (k ≤ a)
  | (.b, k) => decide (k ≤ b)
  | (.c, k) => decide (k ≤ c)

def ExactEight (a b c : Nat) : Prop :=
  a < b ∧ b < c ∧ a+b+c = 8 ∧
  rounded 1 8 a = 0 ∧ rounded 1 8 b = 0 ∧ rounded 1 8 c = 1

variable {V : Type}

/-- Every ordinary expression accepting all exact-fill triples for these
readings also accepts an over-budget triple on direct threshold bits. -/
theorem threshold_obstruction (e : Expr V) (addr : V → Axis × Nat)
    (accept : ∀ a b c, ExactEight a b c → FullRoot e (bits a b c ∘ addr)) :
    FullRoot e (bits 1 3 5 ∘ addr) ∧ 8 < 1+3+5 := by
  have root := majority_full_root e _ _ _
    (accept 0 3 5 (by unfold ExactEight; decide))
    (accept 1 2 5 (by unfold ExactEight; decide))
    (accept 1 3 4 (by unfold ExactEight; decide))
  have vote_eq : majority (bits 0 3 5 ∘ addr) (bits 1 2 5 ∘ addr)
      (bits 1 3 4 ∘ addr) = bits 1 3 5 ∘ addr := by
    funext v
    simp only [majority, Function.comp_apply]
    obtain ⟨axis, k⟩ := addr v
    cases axis <;> simp only [bits, vote] <;> grind
  rw [vote_eq] at root
  exact ⟨root, by decide⟩

open DiscardRoots FiltrationWords

/-- Form P = (U-X)*X and intersect it by two discards with the closed
chain of consecutive arrows on positions zero through n-1. -/
def prefixGuard (n : Nat) (X : Nat → Prop) : Graph Nat :=
  let p := connect (discard (flat (· < n)) (flat X)) (flat X)
  let chain : Graph Nat := ⟨fun _ => False, fun _ => False, Adjacent id n⟩
  discard p (discard p chain)

theorem prefix_iff (n : Nat) (X : Nat → Prop) :
    prefixGuard n X = empty ↔ ∃ k ≤ n, ∀ i, i < n → (X i ↔ i < k) := by
  refine Iff.trans ?_ (word_cut id X n)
  rw [empty_iff]
  constructor
  · rintro ⟨no, _, _⟩ u v edge xv
    have hu : u < n := by
      obtain ⟨i, hi, rfl, rfl⟩ := edge
      exact Nat.lt_trans (Nat.lt_succ_self i) hi
    apply Classical.byContradiction
    intro xu
    exact no u v ⟨.inr (.inr ⟨⟨hu, xu⟩, xv⟩), fun p => p.2 edge⟩
  · intro root
    refine ⟨?_, fun _ p => p.2 ⟨p.1, id⟩, fun _ p => p.2 ⟨p.1, id⟩⟩
    rintro u v ⟨p, missing⟩
    apply missing
    refine ⟨p, ?_⟩
    rcases p with h | h | ⟨⟨_, xu⟩, xv⟩
    · exact h.1.elim
    · exact h.elim
    · exact fun edge => xu (root u v edge xv)

/-- Read one integer coordinate of a table from its signed changes. -/
def decode (x : Nat → Int) (X : Nat → Prop) [DecidablePred X] : Nat → Int
  | 0 => x 0
  | n+1 => decode x X n + if X n then x (n+1) - x n else 0

theorem decode_prefix (x : Nat → Int) (X : Nat → Prop) [DecidablePred X]
    (n k : Nat) (hk : k ≤ n) (cut : ∀ i, i < n → (X i ↔ i < k)) :
    decode x X n = x k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega, decode]
  | succ n ih =>
    by_cases h : k ≤ n
    · have off : ¬ X n := fun z => Nat.not_lt_of_ge h ((cut n (by omega)).mp z)
      rw [decode, ite_eq_right off, Int.add_zero]
      exact ih k h (fun i hi => cut i (by omega))
    · have e : k = n+1 := by omega
      subst k
      have on := (cut n (by omega)).mpr (by omega)
      have pre := ih n (Nat.le_refl n) (fun i hi => (cut i (by omega)).trans (by omega))
      rw [decode, ite_eq_left on, pre]
      omega

/-- For a supplied table of n+1 vectors, the decoded roots are exactly
its rows. The test and the sum read only positions below n. -/
theorem decoded_roots (n : Nat) (x : Nat → V → Int) (z : V → Int) :
    (∃ X : Nat → Bool, prefixGuard n (fun i => X i = true) = empty ∧
      ∀ v, decode (fun i => x i v) (fun i => X i = true) n = z v) ↔
    ∃ k ≤ n, x k = z := by
  constructor
  · rintro ⟨X, guard, out⟩
    obtain ⟨k, hk, cut⟩ := (prefix_iff n _).mp guard
    refine ⟨k, hk, ?_⟩
    funext v
    exact (decode_prefix (fun i => x i v) (fun i => X i = true) n k hk cut).symm.trans (out v)
  · rintro ⟨k, hk, rfl⟩
    have cut : ∀ i, i < n → (decide (i < k) = true ↔ i < k) := by simp
    refine ⟨fun i => decide (i < k), (prefix_iff n _).mpr ⟨k, hk, cut⟩, ?_⟩
    exact fun v => decode_prefix (fun i => x i v) (fun i => decide (i < k) = true) n k hk cut

end LatticeFiltration.CountEquations
