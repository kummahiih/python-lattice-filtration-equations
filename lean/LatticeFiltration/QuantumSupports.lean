import LatticeFiltration.SupportFourier
import LatticeFiltration.LocalExpressions

/-! CCIX. Optional supports at L = 3B+2. The inputs below separate
cyclic placement, sampling of the complex equations and integer counts. -/

namespace LatticeFiltration.QuantumSupports
open Lean.Grind SupportFourier LocalExpressions

/-- Types alternate except for precisely one arc. No arc may
exceed its residue-specific minimum. Counts j are per orientation. -/
theorem tight_arcs {B same j slack : Nat}
    (arcs : same + 2*j = 2*B + 1)
    (perimeter : 60*same + 90*j + 30*slack = 30*(3*B+2)) :
    same = 1 ∧ j = B ∧ slack = 0 := by omega

/-- A nonempty gap needs at least 40 units and an empty gap at least 20.
Consequently the only possible refinement of an arc is 20 and 40. -/
theorem refinement {d filled empty : Nat} (hi : d ≤ 60)
    (need : 1 ≤ filled) (cost : 40*filled + 20*empty ≤ d) :
    filled = 1 ∧ (empty = 0 ∨ (empty = 1 ∧ d = 60)) := by omega

/-- Test the possible offsets of a U site in one V gap. Reflection
handles the second orientation of a same-residue gap. -/
def slots (a start d : Nat) : List Nat :=
  (List.range d).filter fun i =>
    (start+i) % 6 == 3 && decide (2*a < i) && decide (i + 2*a < d)

theorem local_slots :
    slots 7 25 40 = [20] ∧ slots 8 25 40 = [20] ∧ slots 9 25 40 = [20] ∧
    slots 7 5 50 = [16,22,28,34] ∧ slots 8 5 50 = [22,28] ∧
    slots 9 5 50 = [22,28] ∧ slots 7 5 60 = [16,22,28,34,40] ∧
    slots 8 5 60 = [22,28,34,40] ∧ slots 9 5 60 = [22,28,34,40] := by
  decide

/-- In a consecutive list of at most five slots, omitting distance
two precludes three adjacent occupied pairs. -/
def hit (x y : Bool) : Nat := if x && y then 1 else 0

theorem six_after_twelve (a b c d e : Bool)
    (h : hit a c + hit b d + hit c e = 0) :
    hit a b + hit b c + hit c d + hit d e ≤ 2 := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- At each isolated lag the listed products are nonzero. The bound
counts contributions, not permitted slots. -/
theorem no_short_lag {F : Type} [Field F] {B n : Nat} (z p : Nat → F)
    (positive : 1 ≤ B) (count : n ≤ 2*B + 3)
    (nz : ∀ i, i < n → z i ≠ 0)
    (sep : ∀ i j, i < j → j < n → z i ≠ z j)
    (live : ∀ i, i < n → p i ≠ 0)
    (zero : ∀ d : Int, -2*(B : Int) ≤ d → d ≤ 2*(B : Int) → moment n z p d = 0) :
    n = 0 := by
  have vanish := vandermonde n z p (-2*(B : Int)) nz sep
    (by intro d lo hi; exact zero d lo (by omega))
  by_cases h : 0 < n
  · exact False.elim (live 0 h (vanish 0 h))
  · omega

/-- If all roots must meet an arc, three roots cannot have pairwise
disjoint traces in that arc, even if they differ on other arcs. -/
theorem required_arc {V : Type} (e : Expr V) (arc : V → Prop)
    (needed : ∀ f, FullRoot e f → ∃ i, arc i ∧ f i = true)
    (x y z : V → Bool) (hx : FullRoot e x) (hy : FullRoot e y) (hz : FullRoot e z)
    (xy : ∀ i, arc i → x i = true → y i = false)
    (xz : ∀ i, arc i → x i = true → z i = false)
    (yz : ∀ i, arc i → y i = true → z i = false) : False := by
  obtain ⟨i, hi, h⟩ := needed _ (majority_full_root e x y z hx hy hz)
  cases a : x i with
  | true => simp [majority, vote, a, xy i hi a, xz i hi a] at h
  | false =>
    cases b : y i with
    | true => simp [majority, vote, a, b, yz i hi b] at h
    | false => simp [majority, vote, a, b] at h

/-- A single unit and a path of swaps yield all units, over the integers.
Mem is membership in the subgroup, with addition supplied. -/
theorem propagate {V : Type} (Mem : (V → Int) → Prop)
    (add : ∀ x y, Mem x → Mem y → Mem (fun i => x i + y i))
    (u : Nat → V → Int) (first : Mem (u 0))
    (steps : ∀ k, Mem (fun i => u (k+1) i - u k i)) :
    ∀ k, Mem (u k) := by
  intro k
  induction k with
  | zero => exact first
  | succ k ih =>
    have h := add _ _ (steps k) ih
    have eq : (fun i => u (k+1) i - u k i + u k i) = u (k+1) := by
      funext i
      omega
    rw [eq] at h
    exact h

end LatticeFiltration.QuantumSupports
