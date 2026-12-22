import LatticeFiltration.LocalExpressions

/-! CCIV. Majority and the obstruction for two intersecting minimal changes.
The integer, graph and metric interpretations are separate written proofs. -/
namespace LatticeFiltration.SelectionFibers
open LocalExpressions

variable {V : Type}

/-- Flipping the same base bits in two selections turns the vote with
the base into the intersection of the two flip sets. -/
theorem vote_flip (base a b : V → Bool) :
    majority base (fun i => xor (base i) (a i)) (fun i => xor (base i) (b i)) =
    (fun i => xor (base i) (a i && b i)) := by
  funext i
  simp only [majority, vote]
  cases base i <;> cases a i <;> cases b i <;> decide

def Minimal (valid : (V → Bool) → Prop) (s : V → Bool) : Prop :=
  valid s ∧ (∃ i, s i = true) ∧
  ∀ t, valid t → (∃ i, t i = true) → (∀ i, t i = true → s i = true) → t = s

/-- For any ordinary expression accepting the base, two distinct
minimal changes that still give full roots cannot share a bit. -/
theorem disjoint (e : Expr V) (base a b : V → Bool) (root : FullRoot e base)
    (ha : Minimal (fun s => FullRoot e (fun i => xor (base i) (s i))) a)
    (hb : Minimal (fun s => FullRoot e (fun i => xor (base i) (s i))) b)
    (hne : a ≠ b) (j : V) (aj : a j = true) (bj : b j = true) : False := by
  have h := majority_full_root e _ _ _ root ha.1 hb.1
  rw [vote_flip] at h
  have witness : ∃ i, (a i && b i) = true := ⟨j, by simp [aj, bj]⟩
  have left := ha.2.2 (fun i => a i && b i) h witness
    (by intro i hi; simp at hi; exact hi.1)
  have right := hb.2.2 (fun i => a i && b i) h witness
    (by intro i hi; simp at hi; exact hi.2)
  exact hne (left.symm.trans right)

end LatticeFiltration.SelectionFibers
