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

end ThetaCosets
