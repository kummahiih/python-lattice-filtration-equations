import Persistence.Pairing

/-!
CCXXX §2. Exact failure test via the primal and dual residual spaces.
A failure forces a minimal witness in each grade at its own threshold.
The sum of these two thresholds is essential for sufficiency.
-/
noncomputable section
namespace Persistence
open Module Submodule Adaptation
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {p : ℕ}

theorem first_nonneg (h : Normalized M) (d : Between M N p)
    (rank : (⊥ : Submodule ℝ E) < ⊤) : 0 ≤ outgoing N ⊥ := by
  have := discrete_sub d.upper
  have := d.lattice
  obtain ⟨U,hu,lt,e,_⟩ := outgoing_attained (M := N) rank
  have old := d.full.mpr hu
  have b := (d.bounds full_bot old bot_le).1
  rw [cost_bot,cost_bot,sub_zero,sub_zero] at b
  rw [← e,slope,cost_bot,sub_zero]
  exact div_nonneg ((h.nonneg old).trans b) (sub_nonneg.mpr (dim_mono lt.le))

def MinimalHit (M : Submodule ℤ E) (δ : ℝ)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :=
  ∃ U, Minimal M δ U ∧ (inside M U).baseChange (ZMod p) ≤ W

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {L : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (hp : p.Prime) (m : Normalized M) (l : Normalized L)
    (left : (⊥ : Submodule ℝ E) < ⊤) (right : (⊥ : Submodule ℝ F) < ⊤)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (Y : Submodule (ZMod p) (ZMod p ⊗[ℤ] L))
    (g : ℝ) (cutE : finrank ℝ E * (Real.logb 2 p - g) < Real.logb 2 p)
    (cutF : finrank ℝ F * (Real.logb 2 p - g) < Real.logb 2 p)
include hp m l left right cutE cutF

/-- Two normalized grades with original slope gap g. The negation
of strict endpoint separation is exactly the joint cheap-section event
on the original residual spaces and the actual dual annihilator. -/
theorem paired_failure :
    ¬ incoming (preimageGrade W) ⊤ < g + outgoing (preimageGrade Y) ⊥ ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ Real.logb 2 p - g ∧
        MinimalHit (dual M) a (annihilator W) ∧ MinimalHit L b Y := by
  have shift := dual_endpoint hp left W
  have test (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b ≤ Real.logb 2 p - g) :
      (outgoing (preimageGrade (annihilator W)) ⊥ ≤ a ↔ MinimalHit (dual M) a (annihilator W)) ∧
      (outgoing (preimageGrade Y) ⊥ ≤ b ↔ MinimalHit L b Y) := by
    exact ⟨minimal_residual (normalized_dual m) hp _ left ha
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) cutE),
      minimal_residual l hp _ right hb
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) cutF)⟩
  constructor
  · intro fail
    have nonnegA := first_nonneg (normalized_dual m) (preimage_between hp (annihilator W)) left
    have nonnegB := first_nonneg l (preimage_between hp Y) right
    have sum : outgoing (preimageGrade (annihilator W)) ⊥ + outgoing (preimageGrade Y) ⊥ ≤
        Real.logb 2 p - g := by linarith
    have hits := test _ _ nonnegA nonnegB sum
    exact ⟨_,_,nonnegA,nonnegB,sum,hits.1.mp le_rfl,hits.2.mp le_rfl⟩
  · rintro ⟨a,b,ha,hb,sum,hitU,hitV⟩
    have hits := test a b ha hb sum
    linarith [hits.1.mpr hitU,hits.2.mpr hitV]

/-- At the full cutoff on each side this implication is one-way. -/
theorem failure_hits
    (fail : ¬ incoming (preimageGrade W) ⊤ < g + outgoing (preimageGrade Y) ⊥) :
    MinimalHit (dual M) (Real.logb 2 p - g) (annihilator W) ∧
    MinimalHit L (Real.logb 2 p - g) Y := by
  have shift := dual_endpoint hp left W
  have a := first_nonneg (normalized_dual m) (preimage_between hp (annihilator W)) left
  have b := first_nonneg l (preimage_between hp Y) right
  exact ⟨(minimal_residual (normalized_dual m) hp _ left (by linarith) cutE).mp (by linarith),
    (minimal_residual l hp _ right (by linarith) cutF).mp (by linarith)⟩

end Persistence
