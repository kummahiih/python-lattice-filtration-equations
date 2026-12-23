import Std.Tactic

/-!
CCX. Prerequisites on a pair of marked axes and the exponents of a
diagonal tensor metric. The two sets of weights are supplied.
-/
namespace LatticeFiltration.TensorFilters

variable {R C : Type} (a : R → Nat) (b : C → Nat)

/-- A missing pair points to a selected pair in the product order. -/
def bad (X : R → C → Prop) (i i' : R) (j j' : C) : Prop :=
  a i ≤ a i' ∧ b j ≤ b j' ∧ ¬ X i j ∧ X i' j'

/-- The two families of one-coordinate checks suffice, even with ties. -/
theorem no_bad_iff (X : R → C → Prop) :
    (∀ i i' j j', ¬ bad a b X i i' j j') ↔
    (∀ i i' j, a i ≤ a i' → X i' j → X i j) ∧
    (∀ i j j', b j ≤ b j' → X i j' → X i j) := by
  constructor
  · intro h
    constructor
    · intro i i' j hi hx
      exact Classical.byContradiction fun nx =>
        h i i' j j ⟨hi, Nat.le_refl _, nx, hx⟩
    · intro i j j' hj hx
      exact Classical.byContradiction fun nx =>
        h i i j j' ⟨Nat.le_refl _, hj, nx, hx⟩
  · rintro ⟨rows, cols⟩ i i' j j' ⟨hi, hj, nx, hx⟩
    exact nx (rows i i' j hi (cols i' j j' hj hx))

/-- A squared-length threshold never violates a factor prerequisite. -/
theorem product_cut (t : Nat) :
    ∀ i i' j j', ¬ bad a b (fun u v => a u * b v ≤ t) i i' j j' := by
  rintro i i' j j' ⟨hi, hj, nx, hx⟩
  exact nx (Nat.le_trans (Nat.mul_le_mul hi hj) hx)

/-- Row i has width k in an n by m staircase. -/
def row (n m i k : Nat) := (m - k) * (n + 1) + i
def col (n j : Nat) := j * (n + 1)

theorem row_lt (n m i i' k k' : Nat) (hi : i < i') (hw : k' ≤ k) :
    row n m i k < row n m i' k' := by
  have h := Nat.mul_le_mul (show m - k ≤ m - k' by omega) (Nat.le_refl (n + 1))
  unfold row
  omega

theorem col_lt (n j j' : Nat) (hj : j < j') :
    col n j < col n j' :=
  Nat.mul_lt_mul_of_pos_right hj (Nat.succ_pos n)

/-- The same exponent threshold works for every row, including width zero. -/
theorem staircase_cut (n m i j k : Nat) (hi : i ≤ n) (hk : k ≤ m) :
    row n m i k + col n j ≤ m * (n + 1) + n ↔ j ≤ k := by
  unfold row col
  constructor
  · intro h
    by_cases hj : j ≤ k
    · exact hj
    · have gap := Nat.mul_le_mul (show m + 1 ≤ m - k + j by omega) (Nat.le_refl (n + 1))
      simp only [Nat.add_mul, Nat.one_mul] at gap
      omega
  · intro hj
    have bound := Nat.mul_le_mul (show m - k + j ≤ m by omega) (Nat.le_refl (n + 1))
    rw [Nat.add_mul] at bound
    omega

/-- Each side uses each row and column once, so all three gaps vanish. -/
theorem cycle_ties (a₁ a₂ a₃ b₁ b₂ b₃ : Int)
    (h₁ : a₁ + b₂ ≤ a₂ + b₁) (h₂ : a₂ + b₃ ≤ a₃ + b₂)
    (h₃ : a₃ + b₁ ≤ a₁ + b₃) :
    a₁ + b₂ = a₂ + b₁ ∧ a₂ + b₃ = a₃ + b₂ ∧ a₃ + b₁ = a₁ + b₃ := by
  exact ⟨by omega, by omega, by omega⟩

/-- In particular, three strict comparisons are impossible. -/
theorem no_cycle (a₁ a₂ a₃ b₁ b₂ b₃ : Int)
    (h₁ : a₁ + b₂ < a₂ + b₁) (h₂ : a₂ + b₃ < a₃ + b₂)
    (h₃ : a₃ + b₁ < a₁ + b₃) : False := by omega

end LatticeFiltration.TensorFilters
