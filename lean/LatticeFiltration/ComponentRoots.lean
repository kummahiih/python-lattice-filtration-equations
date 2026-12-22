import LatticeFiltration.SelectionFibers

/-! CCV. Root equivalence of the two rectangles after taking the changed
coordinates. This is a relation model of the sealed terms. -/
namespace LatticeFiltration.ComponentRoots

variable {V : Type}

/-- An arrow of the full cut mask or of the square of fixed changes. -/
def FullBad (H : V → V → Prop) (F Y : V → Prop) (u v : V) : Prop :=
  (H u v ∧ ¬ Y u ∧ Y v) ∨ ((Y u ∧ ¬ F u) ∧ (Y v ∧ ¬ F v))

/-- The cut inside the free set and one column for fixed changes. -/
def SparseBad (H : V → V → Prop) (F Y K : V → Prop) (u v : V) : Prop :=
  (H u v ∧ (F u ∧ ¬ Y u) ∧ (F v ∧ Y v)) ∨ ((Y u ∧ ¬ F u) ∧ K v)

/-- K has a marker whenever the frame has a label. On the empty frame
the condition holds vacuously. Only emptiness of the relations agrees. -/
theorem same_roots (H : V → V → Prop) (F Y K : V → Prop)
    (support : ∀ u v, H u v → F u ∧ F v)
    (marker : ∀ _ : V, ∃ v, K v) :
    (∀ u v, ¬ FullBad H F Y u v) ↔ (∀ u v, ¬ SparseBad H F Y K u v) := by
  constructor
  · intro empty u v bad
    unfold SparseBad at bad
    rcases bad with ⟨h, hu, hv⟩ | ⟨fixed, _⟩
    · exact empty u v (Or.inl ⟨h, hu.2, hv.2⟩)
    · exact empty u u (Or.inr ⟨fixed, fixed⟩)
  · intro empty u v bad
    unfold FullBad at bad
    rcases bad with ⟨h, hu, hv⟩ | ⟨fixed, _⟩
    · obtain ⟨fu, fv⟩ := support u v h
      exact empty u v (Or.inl ⟨h, ⟨fu, hu⟩, ⟨fv, hv⟩⟩)
    · obtain ⟨w, hw⟩ := marker u
      exact empty u w (Or.inr ⟨fixed, hw⟩)

end LatticeFiltration.ComponentRoots
