import Persistence.TailSmall
import Persistence.TailInputs

/-!
CCXXX §7. The exponential-moment upper bound on the payment term is
strictly below 4/5 after multiplication by the ambient cardinality.
-/
noncomputable section
namespace Persistence.Payment
open Adaptation Finset
variable {k m p h : ℕ} [Fact p.Prime]

theorem tail (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊) (high : m < h) :
    ∑ t ∈ Icc 1 m, (p:ℝ)^h * ((p:ℝ)^h-1)^t *
        (1 + (((p:ℝ)^t-1)/((p:ℝ)^h-1)) * (p:ℝ)^(h-(m+1)))^k /
        (1 + (p:ℝ)^(h-(m+1)))^⌈(t:ℝ)*Real.logb 2 p/circuitConstant k⌉₊ < 4/5 := by
  let R := fun t : ℕ => ⌈(t:ℝ)*Real.logb 2 p/circuitConstant k⌉₊
  change ∑ t ∈ Icc 1 m, Tail.term p k t (m+1) h (R t) < 4/5
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨scale,tw,t3,cut,binary⟩ := tail_inputs hk hm eq
  rcases hm.eq_or_lt with he|hl
  · subst he
    rw [Icc_self, sum_singleton]
    obtain ⟨big,le,_,cmp⟩ := cut 1 le_rfl le_rfl
    rw [mul_one] at big le
    have ne : p ≠ 4 := by
      have := (Fact.out : p.Prime)
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) this
    rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by omega) with hb|hb|hb
    · subst p
      exact lt_of_le_of_lt (Tail.binary high big) (binary rfl rfl)
    · subst p
      exact Tail.one_three high (t3 rfl rfl) big le (cmp rfl rfl)
    exact Tail.one_five hb high scale big le
  by_cases sm : m = 2 ∧ p = 2
  · obtain ⟨rfl,rfl⟩ := sm
    apply Tail.two_binary high (tw rfl rfl)
    intro t ht lt
    obtain ⟨big,le,cmp,_⟩ := cut t ht lt
    exact ⟨big,le,cmp rfl rfl⟩
  apply Tail.many hl hp (by omega) high scale
  intro t ht lt
  obtain ⟨big,le,_⟩ := cut t ht lt
  exact ⟨big,le⟩

end Persistence.Payment
