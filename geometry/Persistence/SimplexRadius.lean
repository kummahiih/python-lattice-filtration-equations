import Persistence.SimplexFreeAmbient
import Persistence.FirstLossBound

/-! The simplex gives an actual counterexample in every admissible
rank at every prime, without the index cutoff of the wall argument. -/
noncomputable section
namespace Persistence.FirstLoss
open Adaptation
variable {k n p : ℕ} [Fact p.Prime]

theorem radius_simplex (hk : 1 < k) (kn : k ≤ n) :
    circuitConstant k ∈ counterexamples p n ∧
    sInf (counterexamples p n) ≤ circuitConstant k := by
  let : NeZero k := ⟨by omega⟩
  have loss : circuitConstant k ∈ losses p n :=
    ⟨Simplex.space k,_,_,_,_,_,Simplex.lattice k,inferInstance,inferInstance,
      k,Payment.vertexBasis k,_,simplex_config hk kn, Payment.obstruction hk⟩
  have mem := loss_is_counterexample loss
  exact ⟨mem,csInf_le ⟨0,fun _ x => x.1⟩ mem⟩

end Persistence.FirstLoss
