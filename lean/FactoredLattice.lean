import Std.Tactic

/-! Scoped arithmetic checks for factored Gram queries.
These do not formalize lattice geometry or category syntax. -/
namespace FactoredLattice

def dotPairs : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: entries => x * y + dotPairs entries

/-- If no feature has a nonzero product, the queried cross entry is zero. -/
theorem dotPairs_zero (entries : List (Int × Int))
    (h : ∀ p ∈ entries, p.1 = 0 ∨ p.2 = 0) : dotPairs entries = 0 := by
  induction entries with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x, y⟩ := p
    have hz : x = 0 ∨ y = 0 := h (x, y) (by simp)
    have ht : dotPairs tail = 0 := ih (by
      intro q hq
      exact h q (by simp [hq]))
    rcases hz with hx | hy
    · simp [dotPairs, hx, ht]
    · simp [dotPairs, hy, ht]

theorem same_support_different_cross :
    dotPairs [(1, 1), (1, -1)] = 0 ∧ dotPairs [(1, 1), (1, 1)] = 2 := by decide

/-- Integer numerator of a projected entry, cleared by its pivot. -/
def projectedNumerator (pivot entry lhs rhs : Int) : Int :=
  pivot * entry - lhs * rhs

theorem absent_correction (pivot entry lhs rhs : Int) (h : lhs = 0 ∨ rhs = 0) :
    projectedNumerator pivot entry lhs rhs = pivot * entry := by
  rcases h with hl | hr
  · simp [projectedNumerator, hl]
  · simp [projectedNumerator, hr]

/-- The bridge quotient cross entry is negative after clearing its
    positive pivot; it is not the unchanged principal cross entry. -/
theorem bridge_cross_negative (pivot : Int) : projectedNumerator pivot 0 1 1 = -1 := by
  simp [projectedNumerator]

end FactoredLattice
