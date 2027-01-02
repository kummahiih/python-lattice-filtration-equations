import Persistence.FirstLossBound
import Persistence.ObstructionWall

/-! The seven-dimensional right grade refutes both proposed radius
inequalities. The counterexample set allows any number of grades. -/
noncomputable section
namespace Persistence.FirstLoss
open Deformation Adaptation

theorem radius_seven (p : ℕ) [Fact p.Prime] :
    (counterexamples p 7).Nonempty ∧
    sInf (counterexamples p 7) ≤ threshold 7 ∧
    (∀ i, 2 ≤ i → i ≤ 7 → threshold 7 < circuitConstant i) ∧
    7 * threshold 7 < Real.logb 2 p ∧ 7 * circuitConstant 2 < Real.logb 2 p := by
  obtain ⟨cmp,cut,prime⟩ := seven_cutoffs (Fact.out : p.Prime)
  have bound := (upper_bounds (k:=7) (by decide) (le_refl 7)).2.1
  have large : ((7:ℕ):ℝ) * rho 7 < Real.logb 2 p := by
    norm_num
    linarith
  obtain ⟨ne,le⟩ := radius_upper (by decide) large
  exact ⟨ne,le.trans bound,cmp,cut,prime⟩

end Persistence.FirstLoss
