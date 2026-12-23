import Std.Tactic

/-!
CCXI. Restriction and cancellation for an order represented by integer
row and column scores. The enumeration of orders is separate.
-/
namespace LatticeFiltration.TensorSubgrids

def Represents {R C : Type} (a : R → Int) (b : C → Int) (entry : R → C → Nat) : Prop :=
  ∀ i j k l, entry i j ≤ entry k l ↔ a i + b j ≤ a k + b l

/-- Selecting rows and columns preserves all comparisons, including ties. -/
theorem restrict {R C U V : Type} {a : R → Int} {b : C → Int} {entry : R → C → Nat}
    (h : Represents a b entry) (rows : U → R) (cols : V → C) :
    Represents (a ∘ rows) (b ∘ cols) (fun i j => entry (rows i) (cols j)) :=
  fun i j k l => h (rows i) (cols j) (rows k) (cols l)

/-- Each pair records the two scores of a requested comparison.
Equal totals force every weak comparison to be a tie. -/
theorem balanced_ties (xs : List (Int × Int)) (weak : ∀ p ∈ xs, p.1 ≤ p.2) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum ∧
    ((xs.map Prod.fst).sum = (xs.map Prod.snd).sum → ∀ p ∈ xs, p.1 = p.2) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := weak p (by simp)
    obtain ⟨le, ties⟩ := ih (fun q hq => weak q (List.mem_cons.mpr (Or.inr hq)))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro balance q hq
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      omega
    · exact ties (by omega) q hm

/-- A sum of compatible gaps is strict exactly when some summand is strict. -/
theorem strict_sum (xs : List (Int × Int)) (weak : ∀ p ∈ xs, p.1 ≤ p.2) :
    (xs.map Prod.fst).sum < (xs.map Prod.snd).sum ↔ ∃ p ∈ xs, p.1 < p.2 := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := weak p (by simp)
    have tail : ∀ q ∈ xs, q.1 ≤ q.2 :=
      fun q hq => weak q (List.mem_cons.mpr (Or.inr hq))
    have le := (balanced_ties xs tail).1
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro lt
      by_cases h : p.1 < p.2
      · exact ⟨p, by simp, h⟩
      · obtain ⟨q, hq, hlt⟩ := (ih tail).mp (by omega)
        exact ⟨q, List.mem_cons.mpr (Or.inr hq), hlt⟩
    · rintro ⟨q, hq, hlt⟩
      rcases List.mem_cons.mp hq with he | hm
      · subst q
        omega
      · have lt := (ih tail).mpr ⟨q, hm, hlt⟩
        omega

variable (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Int)

/-- The strict four-by-four example needs all rows and columns. -/
theorem four_by_four (h₁ : a₁ + b₂ < a₂ + b₁) (h₂ : a₂ + b₃ < a₁ + b₄)
    (h₃ : a₃ + b₄ < a₄ + b₃) (h₄ : a₄ + b₁ < a₃ + b₂) : False := by omega

/-- T41 compares 12 to 21, 24 to 33, 23 to 14 and 31 to 22. -/
theorem t41 (h₁ : a₁ + b₂ ≤ a₂ + b₁) (h₂ : a₂ + b₄ ≤ a₃ + b₃)
    (h₃ : a₂ + b₃ ≤ a₁ + b₄) (h₄ : a₃ + b₁ ≤ a₂ + b₂) :
    a₁ + b₂ = a₂ + b₁ ∧ a₂ + b₄ = a₃ + b₃ ∧
    a₂ + b₃ = a₁ + b₄ ∧ a₃ + b₁ = a₂ + b₂ :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- T42 compares 13 to 21, 24 to 32, 22 to 14 and 31 to 23. -/
theorem t42 (h₁ : a₁ + b₃ ≤ a₂ + b₁) (h₂ : a₂ + b₄ ≤ a₃ + b₂)
    (h₃ : a₂ + b₂ ≤ a₁ + b₄) (h₄ : a₃ + b₁ ≤ a₂ + b₃) :
    a₁ + b₃ = a₂ + b₁ ∧ a₂ + b₄ = a₃ + b₂ ∧
    a₂ + b₂ = a₁ + b₄ ∧ a₃ + b₁ = a₂ + b₃ :=
  ⟨by omega, by omega, by omega, by omega⟩

end LatticeFiltration.TensorSubgrids
