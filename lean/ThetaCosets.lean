import Std

namespace ThetaCosets

/-- A shell predicate pulls back to disjoint even and odd charts on the line.
The argument applies to any choice of norm and shell radius. -/
theorem parity_shell (shell : Int → Prop) (x : Int) :
    shell x ↔
      (∃ k : Int, x = 2*k ∧ shell (2*k)) ∨
      (∃ k : Int, x = 2*k+1 ∧ shell (2*k+1)) := by
  constructor
  · intro hx
    by_cases h : x = 2*(x/2)
    · exact Or.inl ⟨x/2, h, h ▸ hx⟩
    · have h' : x = 2*(x/2)+1 := by omega
      exact Or.inr ⟨x/2, h', h' ▸ hx⟩
  · rintro (⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩) <;> exact hk

theorem parity_chart_unique (k l r s : Int)
    (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (h : 2*k+r = 2*l+s) : k = l ∧ r = s := by omega

/-- Finite shell counts add over disjoint chart labels. Lists count with
multiplicity. Completeness and uniqueness of the chosen charts are separate
geometric obligations. -/
theorem fiber_shell_count {X Y : Type} (ys : List Y) (xs : Y → List X)
    (onShell : Y → X → Bool) :
    (ys.flatMap (fun y => (xs y).filter (onShell y))).length =
      (ys.map (fun y => ((xs y).filter (onShell y)).length)).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Denominator-cleared completion of the square in a binary Gram chart. -/
theorem binary_square (a b c x y : Int) :
    a * (a*x^2 + 2*b*x*y + c*y^2) =
      (a*x + b*y)^2 + (a*c - b^2)*y^2 := by grind

end ThetaCosets
