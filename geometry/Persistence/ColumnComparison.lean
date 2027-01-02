import Persistence.ColumnLower
import Persistence.ColumnUpper

/-!
CCXXX §7. Compare actual full-rank column matrices, including matrices with
zero columns. The analytic tail bound is an explicit separate hypothesis.
-/
noncomputable section
namespace Persistence.Payment
open Module Submodule Finset
variable {k h p m : ℕ} [Fact p.Prime]

namespace Columns

theorem separate (P : (Fin k → Fin h → ZMod p) → Prop)
    (hz : ∀ v, (∃ i, v i = 0) → P v) :
    {v | span (ZMod p) (Set.range v) = ⊤ ∧ P v}.ncard =
      {v : Fin k → Fin h → ZMod p |
        span (ZMod p) (Set.range v) = ⊤ ∧ ∃ i, v i = 0}.ncard +
      {v : Fin k → Point p h | spans v ∧ P (unpack v)}.ncard := by
  classical
  let Z := {v : Fin k → Fin h → ZMod p |
    span (ZMod p) (Set.range v) = ⊤ ∧ ∃ i, v i = 0}
  let T := {v | span (ZMod p) (Set.range v) = ⊤ ∧ P v ∧ ∀ i, v i ≠ 0}
  have eq : {v | span (ZMod p) (Set.range v) = ⊤ ∧ P v} = Z ∪ T := by
    ext v
    constructor
    · rintro ⟨s,a⟩
      by_cases c : ∃ i, v i = 0
      · exact Or.inl ⟨s,c⟩
      exact Or.inr ⟨s,a,not_exists.mp c⟩
    rintro (⟨s,c⟩ | ⟨s,a,_⟩)
    · exact ⟨s,hz v c⟩
    exact ⟨s,a⟩
  have dis : Disjoint Z T := by
    rw [Set.disjoint_left]
    rintro v ⟨_,i,h⟩ ⟨_,_,ne⟩
    exact ne i h
  let e : T ≃ {v : Fin k → Point p h | spans v ∧ P (unpack v)} :=
    { toFun := fun v => ⟨fun i => ⟨v.val i,v.property.2.2 i⟩,v.property.1,v.property.2.1⟩
      invFun := fun v => ⟨unpack v.val,v.property.1,v.property.2,fun i => (v.val i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eq,Set.ncard_union_eq dis,← Nat.card_coe_set_eq T,Nat.card_congr e,Nat.card_coe_set_eq]

end Columns

open Columns in
/-- Uniform full-rank matrices. Every zero column is shared by the two events.
With nonzero columns only, even dropping the rank condition on the competing
event gives the claimed comparison. -/
theorem columns (R : ℕ → ℕ) (pm : 1 ≤ m) (hm : m < h) (slack : h+5 ≤ k)
    (tail : ∑ t ∈ Icc 1 m, (p:ℝ)^h * (((p:ℝ)^h-1)^t) *
      (1 + (((p:ℝ)^t-1)/((p:ℝ)^h-1)) * (p:ℝ)^(h-(m+1)))^k /
      (1 + (p:ℝ)^(h-(m+1)))^(R t) < 4/5) :
    {v : Fin k → Fin h → ZMod p |
      span (ZMod p) (Set.range v) = ⊤ ∧ Compete m R v}.ncard ≤
    {v : Fin k → Fin h → ZMod p |
      span (ZMod p) (Set.range v) = ⊤ ∧ Extra v}.ncard := by
  classical
  rw [separate (Compete m R) (fun _ z => Or.inl z),separate Extra (fun _ z => Or.inl z)]
  apply Nat.add_le_add_left
  have hh : 2 ≤ h := by omega
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pos : 0 < (p:ℝ)^h - 1 := by linarith [four (p := p) hh]
  have hi := upper (k := k) (p := p) (m := m) hh R
    (by positivity : 0 ≤ (p:ℝ)^(h-(m+1)))
  have cmp := hi.trans ((mul_le_mul_of_nonneg_right tail.le
    (pow_nonneg pos.le k)).trans (lower hh slack))
  have card := (Nat.cast_le (α := ℝ)).mp (le_of_mul_le_mul_left cmp (by positivity))
  apply (Set.ncard_le_ncard (fun _ hv => hv.2)).trans (card.trans ?_)
  exact Set.ncard_le_ncard fun _ hv => ⟨hv.1,Or.inr hv.2⟩

end Persistence.Payment
