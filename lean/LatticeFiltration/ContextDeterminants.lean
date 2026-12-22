import Std

/-! CCIV. The incidence part of the two-sided determinant test.
The determinant evaluations themselves are proved on paper. -/
namespace LatticeFiltration.ContextDeterminants

variable {α : Type}

structure Network (α : Type) where
  port : α → Prop
  edge : α → α → Prop

def product (X Y : Network α) : Network α :=
  ⟨fun a => X.port a ∨ Y.port a,
   fun a b => X.edge a b ∨ Y.edge a b ∨ (X.port a ∧ Y.port b)⟩

/-- Two copies of a listing of all labels except i. -/
def flank (i : α) : Network α :=
  ⟨fun a => a ≠ i, fun a b => a ≠ i ∧ b ≠ i⟩

def probe (X : Network α) (i j : α) : Network α :=
  product (product (flank i) X) (flank j)

/-- Removing one column on the right and one row on the left
leaves the chosen entry untouched, even when some ports are absent. -/
theorem target (X : Network α) (i j : α) :
    (probe X i j).edge i j ↔ X.edge i j := by
  simp [probe, product, flank]

theorem diagonal_port (X : Network α) (i : α) :
    (probe X i i).port i ↔ X.port i := by
  simp [probe, product, flank]

/-- Every other pair of exposed labels is filled by the context. -/
theorem filled (X : Network α) (i j a b : α)
    (ha : (probe X i j).port a) (hb : (probe X i j).port b)
    (hne : a ≠ i ∨ b ≠ j) : (probe X i j).edge a b := by
  simp only [probe, product, flank] at *
  grind

/-- The selected ports and selected entries determine the state. -/
theorem separate (X Y : Network α)
    (ports : ∀ i, (probe X i i).port i ↔ (probe Y i i).port i)
    (edges : ∀ i j, (probe X i j).edge i j ↔ (probe Y i j).edge i j) :
    X = Y := by
  have hp : X.port = Y.port := by
    funext i
    exact propext (by simpa only [diagonal_port] using ports i)
  have he : X.edge = Y.edge := by
    funext i j
    exact propext (by simpa only [target] using edges i j)
  cases X
  cases Y
  simp_all

end LatticeFiltration.ContextDeterminants
