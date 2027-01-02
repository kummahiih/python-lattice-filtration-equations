import Persistence.ColumnEvents

/-! Counting nonzero columns and their tuples for CCXXX §7. -/
noncomputable section
namespace Persistence.Payment.Columns
open Module Submodule Finset
variable {k h p : ℕ} [Fact p.Prime]

abbrev Point (p h : ℕ) := {x : Fin h → ZMod p // x ≠ 0}

def unpack (v : Fin k → Point p h) (i : Fin k) := (v i).val

theorem card_filter {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = #{x | P x} := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype P

theorem union_bound {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) (Q : β → α → Prop)
    (cover : ∀ x, P x → ∃ j, Q j x) :
    ({x | P x}.ncard : ℝ) ≤ ∑ j, ({x | Q j x}.ncard : ℝ) := by
  classical
  simp_rw [card_filter,← sum_boole]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · obtain ⟨j,hj⟩ := cover x h
    simpa [hj] using
      (single_le_sum (f := fun i => if Q i x then (1:ℝ) else 0)
        (fun i _ => by split <;> norm_num) (mem_univ j))
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem card_nonzero {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [Fintype {x : V // x ≠ 0}] :
    (Fintype.card {x : V // x ≠ 0} : ℝ) = (p:ℝ)^(finrank (ZMod p) V) - 1 := by
  classical
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [Fintype.card_subtype_compl (fun x : V => x = 0),Fintype.card_subtype_eq,
    Nat.cast_sub pos,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  push_cast
  rfl

theorem card_point : (Fintype.card (Point p h) : ℝ) = (p:ℝ)^h - 1 := by
  rw [card_nonzero (p := p),finrank_pi,Fintype.card_fin]

theorem card_point_in (Y : Submodule (ZMod p) (Fin h → ZMod p)) :
    ({x : Point p h | x.val ∈ Y}.ncard : ℝ) =
      (p:ℝ)^(finrank (ZMod p) Y) - 1 := by
  classical
  let e : {x : Point p h | x.val ∈ Y} ≃ {x : Y // x ≠ 0} :=
    { toFun := fun x => ⟨⟨x.1.1,x.2⟩,fun h => x.1.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨⟨x.1.1,fun h => x.2 (Subtype.ext h)⟩,x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,card_nonzero (p := p)]

theorem card_all (Y : Submodule (ZMod p) (Fin h → ZMod p)) :
    ({v : Fin k → Point p h | ∀ i, unpack v i ∈ Y}.ncard : ℝ) =
      ((p:ℝ)^(finrank (ZMod p) Y) - 1)^k := by
  classical
  let e : {v : Fin k → Point p h | ∀ i, unpack v i ∈ Y} ≃
      (Fin k → {x : Point p h | x.val ∈ Y}) :=
    { toFun := fun v i => ⟨v.1 i,v.2 i⟩
      invFun := fun v => ⟨fun i => (v i).1,fun i => (v i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,
    Fintype.card_pi_const, Nat.cast_pow,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,card_point_in]

theorem four (hh : 2 ≤ h) : 4 ≤ (p:ℝ)^h := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ (2:ℝ)^h := pow_le_pow_right₀ (by norm_num) hh
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hp h

end Persistence.Payment.Columns
