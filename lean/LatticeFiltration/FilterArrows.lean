import Std.Tactic

/-!
Directed comparisons in a finite flag. The inputs are entry indices,
not a procedure for finding the filtration of a lattice.
-/
namespace LatticeFiltration.FilterArrows

variable {V : Type} (j : V → Nat) (X : V → Prop)

/-- A missing prerequisite and a selected target. -/
def bad (u v : V) : Prop := j u ≤ j v ∧ ¬ X u ∧ X v

theorem no_bad_iff (top : Nat) (pos : ∀ v, 0 < j v) (bound : ∀ v, j v ≤ top) :
    (∀ u v, ¬ bad j X u v) ↔
    ∃ i ≤ top, ∀ v, X v ↔ j v ≤ i := by
  constructor
  · intro h
    have find : ∀ n : Nat, (∀ v, X v → j v ≤ n) →
        ∃ i ≤ n, ∀ v, X v ↔ j v ≤ i := by
      intro n
      induction n with
      | zero =>
        intro cap
        refine ⟨0, Nat.le_refl _, ?_⟩
        intro v
        refine ⟨cap v, ?_⟩
        intro hv
        have hp := pos v
        omega
      | succ n ih =>
        intro cap
        by_cases hit : ∃ v, X v ∧ j v = n+1
        · obtain ⟨v, xv, ev⟩ := hit
          refine ⟨n+1, Nat.le_refl _, fun u => ⟨cap u, ?_⟩⟩
          intro hu
          exact Classical.byContradiction fun xu =>
            h u v ⟨by omega, xu, xv⟩
        · have smaller : ∀ v, X v → j v ≤ n := by
            intro v xv
            have hv := cap v xv
            have neq : j v ≠ n+1 := fun e => hit ⟨v, xv, e⟩
            omega
          obtain ⟨i, hi, ok⟩ := ih smaller
          exact ⟨i, by omega, ok⟩
    exact find top (fun v _ => bound v)
  · rintro ⟨i, _, initial⟩ u v ⟨huv, xu, xv⟩
    exact xu ((initial u).mpr (Nat.le_trans huv ((initial v).mp xv)))

/-- Every missing point of the upper stage points to every selected
point outside the lower stage, even for an arbitrary selection. -/
theorem rectangle_in (i : Nat) (u v : V)
    (hu : j u ≤ i+1 ∧ ¬ X u) (hv : X v ∧ i < j v) :
    bad j X u v :=
  ⟨Nat.le_trans hu.1 hv.2, hu.2, hv.1⟩

theorem between (i : Nat) (lo : ∀ u, j u ≤ i → X u)
    (hi : ∀ v, X v → j v ≤ i+1) (u v : V) :
    bad j X u v ↔ (j u ≤ i+1 ∧ ¬ X u) ∧ (X v ∧ i < j v) := by
  constructor
  · rintro ⟨huv, xu, xv⟩
    have h := hi v xv
    have e : ¬ j u ≤ i := fun le => xu (lo u le)
    exact ⟨⟨by omega, xu⟩, xv, by omega⟩
  · rintro ⟨hu, hv⟩
    exact rectangle_in j X i u v hu hv

/-- Subtracting a new order leaves the old violations of the new stages. -/
theorem removed (newEntry : V → Nat) (u v : V) :
    (j u ≤ j v ∧ ¬ newEntry u ≤ newEntry v) ↔
    ∃ i, bad j (fun w => newEntry w ≤ i) u v := by
  constructor
  · rintro ⟨le, missing⟩
    exact ⟨newEntry v, le, missing, Nat.le_refl _⟩
  · rintro ⟨i, le, hu, hv⟩
    exact ⟨le, fun h => hu (Nat.le_trans h hv)⟩

/-- A missing reverse arrow reads a zero-or-one gap. -/
theorem missing_reverse (r d : Nat) (lo : d ≤ r) (hi : r ≤ d+1) :
    (¬ r ≤ d) ↔ r - d = 1 := by omega

/-- Updating the counts for even and odd numbers of deletions. -/
theorem parity_step (a b r d : Nat) (ha : b ≤ a) (hr : d ≤ r) :
    (a*r + b*d) - (a*d + b*r) = (a-b)*(r-d) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show b+x-b = x by omega, show d+y-d = y by omega]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- At least two draws separate distinct positive row totals. -/
theorem power_gap (a b k : Nat) (ha : 0 < a) (hab : a < b) :
    a^(k+2) + 2 < b^(k+2) := by
  induction k with
  | zero =>
    change a^2 + 2 < b^2
    rw [Nat.pow_two, Nat.pow_two]
    have h := Nat.mul_le_mul (show a+1 ≤ b by omega) (show a+1 ≤ b by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
    omega
  | succ k ih =>
    rw [Nat.pow_succ a (k+2), Nat.pow_succ b (k+2)]
    have h := Nat.mul_lt_mul_of_pos_right ih ha
    have g := Nat.mul_le_mul_left (b^(k+2)) (show a ≤ b by omega)
    rw [Nat.add_mul, Nat.two_mul] at h
    omega

theorem separated (a b k x y : Nat) (ha : 0 < a) (hab : a < b)
    (hx : 2*x ≤ a^(k+2)+1) (hy : b^(k+2) ≤ 2*y+1) :
    x < y := by
  have gap := power_gap a b k ha hab
  omega

end LatticeFiltration.FilterArrows
