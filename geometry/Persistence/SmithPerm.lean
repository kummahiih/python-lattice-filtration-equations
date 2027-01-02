import Persistence.SmithBounds

/-! CCXXIX §3.2. Assign the largest and smallest factors to the two
disjoint blocks in a single permutation, including empty blocks. -/
namespace Persistence.Smith
open Finset

theorem perm {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (size : Fintype.card ι = d) (A B : Finset ι) (dis : Disjoint A B) :
    ∃ e : ι ≃ Fin d, (∀ i, i ∈ A ↔ d-A.card ≤ (e i).val) ∧
      (∀ i, i ∈ B ↔ (e i).val < B.card) := by
  let C := (A ∪ B)ᶜ
  have room := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis,size] at room
  have middle : C.card = d - (A.card + B.card) := by
    unfold C
    rw [card_compl,size,card_union_of_disjoint dis]
  have rest (i : ι) (ha : i ∉ A) (hb : i ∉ B) : i ∈ C := by simp [C,ha,hb]
  let f (i : ι) : ℕ :=
    if ha : i ∈ A then d - A.card + (A.equivFin ⟨i,ha⟩).val
    else if hb : i ∈ B then (B.equivFin ⟨i,hb⟩).val
    else B.card + (C.equivFin ⟨i,rest i ha hb⟩).val
  have place (i : ι) :
      f i < d ∧ (i ∈ A ↔ d-A.card ≤ f i) ∧ (i ∈ B ↔ f i < B.card) := by
    unfold f
    split
    · next ha =>
        have hb := disjoint_left.mp dis ha
        simp only [ha,hb,true_iff,false_iff]
        omega
    next ha =>
      split
      · next hb => simp only [ha,hb,true_iff,false_iff]; omega
      · next hb => simp only [ha,hb,false_iff]; omega
  have inj : Function.Injective f := by
    intro i j eq
    have aij : i ∈ A ↔ j ∈ A := by rw [(place i).2.1,(place j).2.1,eq]
    have bij : i ∈ B ↔ j ∈ B := by rw [(place i).2.2,(place j).2.2,eq]
    unfold f at eq
    by_cases ha : i ∈ A
    · rw [dite_eq_left ha,dite_eq_left (aij.mp ha)] at eq
      exact congrArg Subtype.val (A.equivFin.injective (Fin.ext (Nat.add_left_cancel eq)))
    rw [dite_eq_right ha,dite_eq_right (mt aij.mpr ha)] at eq
    by_cases hb : i ∈ B
    · rw [dite_eq_left hb,dite_eq_left (bij.mp hb)] at eq
      exact congrArg Subtype.val (B.equivFin.injective (Fin.ext eq))
    rw [dite_eq_right hb,dite_eq_right (mt bij.mpr hb)] at eq
    exact congrArg Subtype.val (C.equivFin.injective (Fin.ext (Nat.add_left_cancel eq)))
  let g : ι → Fin d := fun i => ⟨f i,(place i).1⟩
  have onto : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h => inj (congrArg Fin.val h),by rw [Fintype.card_fin,size]⟩
  exact ⟨Equiv.ofBijective g onto,fun i => (place i).2.1,fun i => (place i).2.2⟩

end Persistence.Smith
