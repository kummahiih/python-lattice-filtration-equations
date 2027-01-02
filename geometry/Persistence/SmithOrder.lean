import Persistence.SmithBounds

/-! CCXXIX §3. Choose a lexicographic minimum among the attainable
positive diagonals. A gcd update cannot decrease its first changed entry. -/
namespace Persistence.Smith
variable {d : ℕ}

private theorem least_prefix (P : (Fin d → ℕ) → Prop) (witness : ∃ v, P v) (k : ℕ) :
    ∃ v, P v ∧ ∀ w, P w → ∀ i : Fin d, i.val < k →
      (∀ j, j < i → w j = v j) → v i ≤ w i := by
  classical
  induction k with
  | zero =>
    obtain ⟨v,hv⟩ := witness
    exact ⟨v,hv,fun _ _ _ bad => (Nat.not_lt_zero _ bad).elim⟩
  | succ k ih =>
    obtain ⟨v,hv,hmin⟩ := ih
    by_cases hk : k < d
    · let i : Fin d := ⟨k,hk⟩
      let good (n : ℕ) := ∃ w, P w ∧ (∀ j, j < i → w j = v j) ∧ w i = n
      have ex : ∃ n, good n := ⟨v i,v,hv,fun _ _ => rfl,rfl⟩
      obtain ⟨u,hu,agree,eq⟩ := Nat.find_spec ex
      refine ⟨u,hu,?_⟩
      intro w hw j hj same
      rcases lt_or_eq_of_le (show j ≤ i by change j.val ≤ k; omega) with lt|rfl
      · rw [agree _ lt]
        exact hmin w hw j lt (fun x hx => (same x hx).trans (agree x (hx.trans lt)))
      rw [eq]
      exact Nat.find_min' ex ⟨w,hw,fun x hx => (same x hx).trans (agree x hx),rfl⟩
    exact ⟨v,hv,fun w hw i _ => hmin w hw i (by omega)⟩

theorem ordered_exists (P : (Fin d → ℕ) → Prop)
    (witness : ∃ v, P v) (pos : ∀ v, P v → ∀ i, 0 < v i)
    (update : ∀ v, P v → ∀ i j : Fin d, i < j →
      P (fun k => if k = i then Nat.gcd (v i) (v j)
        else if k = j then Nat.lcm (v i) (v j) else v k)) :
    ∃ v, P v ∧ ∀ i j, i ≤ j → v i ∣ v j := by
  obtain ⟨v,hv,hmin⟩ := least_prefix P witness d
  refine ⟨v,hv,?_⟩
  intro i j ij
  rcases ij.eq_or_lt with rfl|lt
  · exact dvd_refl _
  have low := hmin _ (update v hv i j lt) i i.isLt
    (fun k hk => by simp [hk.ne,(hk.trans lt).ne])
  simp only [ite_true] at low
  have eq := le_antisymm low (Nat.le_of_dvd (pos v hv i) (Nat.gcd_dvd_left _ _))
  exact eq.symm ▸ Nat.gcd_dvd_right (v i) (v j)

end Persistence.Smith
