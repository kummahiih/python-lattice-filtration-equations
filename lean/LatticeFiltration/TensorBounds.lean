import Std.Tactic
import Init.Data.Rat.Lemmas

/-!
Lift a feasible point through one variable elimination. Each row says
that a t + b is nonnegative. Any fixed right-hand side is included in b.
-/
namespace LatticeFiltration.TensorBounds

private theorem rising {a t u : Rat} (b : Rat) (ha : 0 ≤ a) (move : t ≤ u) :
    a * t + b ≤ a * u + b :=
  Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left move ha)

private theorem falling {a t u : Rat} (b : Rat) (ha : a ≤ 0) (move : t ≤ u) :
    a * u + b ≤ a * t + b := by
  have pos := Rat.neg_le_neg ha
  rw [Rat.neg_zero] at pos
  have h := Rat.mul_le_mul_of_nonneg_left move pos
  rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_le_neg_iff] at h
  exact Rat.add_le_add_right.mpr h

private theorem unscale {c y : Rat} (hc : 0 < c) (h : 0 ≤ c * y) : 0 ≤ y := by
  refine Rat.le_of_mul_le_mul_left ?_ hc
  rw [Rat.mul_zero]
  exact h

/-- The two terms containing t cancel at every point. -/
private theorem combine (a b c d t : Rat) :
    -c * (a * t + b) + a * (c * t + d) = -c * b + a * d := by
  rw [Rat.mul_add, Rat.mul_add, Rat.neg_mul c (a * t), ← Rat.mul_assoc c a t,
      Rat.mul_comm c a, Rat.mul_assoc a c t, Rat.add_assoc,
      Rat.add_left_comm (-c * b), ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

/-- If the previous point violates the next row, move to that row's root.
Rows facing the same way improve. For each opposing row the combined
inequality reduces at the root to a positive multiple of that row. -/
theorem extend {I : Type} (rows : List I) (a : I → Int) (b : I → Rat)
    (hz : ∀ i ∈ rows, a i = 0 → 0 ≤ b i)
    (hp : ∀ i ∈ rows, ∀ j ∈ rows, 0 < a i → a j < 0 →
      0 ≤ ((-a j : Int) : Rat) * b i + (a i : Rat) * b j) :
    ∃ t : Rat, ∀ i ∈ rows, 0 ≤ (a i : Rat) * t + b i := by
  induction rows with
  | nil => exact ⟨0, by simp⟩
  | cons i rows ih =>
    have mem : ∀ j ∈ rows, j ∈ i :: rows := fun j hj => List.mem_cons.mpr (Or.inr hj)
    obtain ⟨t, old⟩ := ih (fun j hj => hz j (mem j hj))
      (fun j hj k hk => hp j (mem j hj) k (mem k hk))
    by_cases ok : 0 ≤ (a i : Rat) * t + b i
    · exact ⟨t, List.forall_mem_cons.mpr ⟨ok, old⟩⟩
    have nz : a i ≠ 0 := by
      intro z
      apply ok
      rw [z, Rat.intCast_zero, Rat.zero_mul, Rat.zero_add]
      exact hz i (by simp) z
    let u := -(b i) / (a i : Rat)
    have tight : (a i : Rat) * u + b i = 0 := by
      have ne : (a i : Rat) ≠ 0 := fun h => nz (Rat.intCast_eq_zero_iff.mp h)
      unfold u
      rw [Rat.mul_comm, Rat.div_mul_cancel ne, Rat.neg_add_cancel]
    have sat : 0 ≤ (a i : Rat) * u + b i := by
      rw [tight]
      exact Rat.le_refl
    refine ⟨u, List.forall_mem_cons.mpr ⟨sat, ?_⟩⟩
    intro j hj
    by_cases pos : 0 < a i
    · have ha := Rat.intCast_pos.mpr pos
      have move : t ≤ u := by
        rcases Rat.le_total (a := t) (b := u) with good | bad
        · exact good
        · exact False.elim (ok (Rat.le_trans sat (rising (b i) (Rat.le_of_lt ha) bad)))
      by_cases neg : a j < 0
      · have pair := hp i (by simp) j (mem j hj) pos neg
        rw [Rat.intCast_neg, ← combine (a i) (b i) (a j) (b j) u,
            tight, Rat.mul_zero, Rat.zero_add] at pair
        exact unscale ha pair
      · exact Rat.le_trans (old j hj) (rising (b j) (Rat.intCast_nonneg.mpr (by omega)) move)
    · have neg : a i < 0 := by omega
      have ha := Rat.intCast_nonpos.mpr (show a i ≤ 0 by omega)
      have move : u ≤ t := by
        rcases Rat.le_total (a := u) (b := t) with good | bad
        · exact good
        · exact False.elim (ok (Rat.le_trans sat (falling (b i) ha bad)))
      by_cases p : 0 < a j
      · have pair := hp j (mem j hj) i (by simp) p neg
        rw [Rat.intCast_neg, ← combine (a j) (b j) (a i) (b i) u,
            tight, Rat.mul_zero, Rat.add_zero] at pair
        have scale : 0 < -(a i : Rat) := by
          rw [← Rat.intCast_neg]
          exact Rat.intCast_pos.mpr (by omega)
        exact unscale scale pair
      · exact Rat.le_trans (old j hj) (falling (b j) (Rat.intCast_nonpos.mpr (by omega)) move)

end LatticeFiltration.TensorBounds
