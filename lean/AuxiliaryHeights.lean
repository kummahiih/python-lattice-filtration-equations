import Std

/-! CLXVIII. Integer exponents for rational height budgets and two
polynomial identities. The conjugate-place product formula is external. -/
namespace AuxiliaryHeights

/-- v is the local order of the datum, w that of the multiplier.
A real factor contributes w, a finite denominator contributes the max. -/
def cost (v w : Int) : Int := w + max 0 (-(v+w))

theorem split (v w : Int) :
    cost v w = -v + max 0 (v+w) := by
  unfold cost
  omega

theorem optimum (v w : Int) :
    cost v (-v) ≤ cost v w ∧ (cost v (-v) = cost v w ↔ w ≤ -v) := by
  rw [split, split]
  omega

/-- Any finite sum of places with positive integer weights. This avoids
logarithms. The individual inequalities hold before aggregation. -/
structure Place where
  v : Int
  w : Int
  weight : Int
  positive : 0 < weight

def total (places : List Place) (f : Place → Int) : Int :=
  (places.map (fun x => x.weight * f x)).sum

theorem sharp (places : List Place) :
    total places (fun x => -x.v) ≤ total places (fun x => cost x.v x.w) ∧
    (total places (fun x => -x.v) = total places (fun x => cost x.v x.w) ↔
      ∀ x ∈ places, x.w ≤ -x.v) := by
  induction places with
  | nil => simp [total]
  | cons a xs ih =>
    have h := a.positive
    have le : -a.v ≤ cost a.v a.w := by
      rw [split]
      omega
    have weak := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt h)
    have eq : a.weight * -a.v = a.weight * cost a.v a.w ↔ a.w ≤ -a.v := by
      have single : -a.v = cost a.v a.w ↔ a.w ≤ -a.v := by
        rw [split]
        omega
      rw [← single]
      constructor
      · intro same
        have strict := fun hlt : -a.v < cost a.v a.w => Int.mul_lt_mul_of_pos_left hlt h
        omega
      · intro same
        rw [same]
    simp only [total, List.map_cons, List.sum_cons, List.forall_mem_cons] at ih ⊢
    refine ⟨by omega, ?_⟩
    rw [← ih.2, ← eq]
    omega

/-- For at least one auxiliary column, the separate lower bounds on
the scalar and volume exponents are attained exactly by a common witness. -/
theorem coupled {m a r a₀ r₀ : Int} (hm : 0 < m) (ha : a₀ ≤ a) (hr : r₀ ≤ r) :
    m*a₀ + r₀ ≤ m*a + r ∧ (m*a₀ + r₀ = m*a + r ↔ a₀ = a ∧ r₀ = r) := by
  have h := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt hm)
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq
    have same : a₀ = a := by
      apply Classical.byContradiction
      intro hne
      have := Int.mul_lt_mul_of_pos_left (show a₀ < a by omega) hm
      omega
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- In a plane the loss in Hadamard's inequality is the squared dot product. -/
theorem plane (a b c d : Int) :
    (a*c + b*d)^2 + (a*d - b*c)^2 = (a^2 + b^2) * (c^2 + d^2) := by
  grind

/-- Independent scaling of the first column by u and the second by g. -/
theorem corrected (a b c d u g : Int) :
    (a*u * (d*g) - b*u * (c*g))^2 = (a*d - b*c)^2 * u^2 * g^2 := by
  grind

end AuxiliaryHeights
