import Persistence.Hyperplane
import Persistence.Threshold
import Persistence.TraceRigidity

/-! CCXXX Proposition 4.2, including identification of the hyperplane in §9. -/
noncomputable section
namespace Persistence.Adaptation
open Matrix Submodule Module Deformation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M]
    {U : Submodule ℝ E} {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {a : ℝ}

/-- The original vectors form a basis of the saturated section.
The same signs give both the Gram matrix and the equation of U. -/
def WallConfiguration (M : Submodule ℤ E) (v : ι → E) (U : Submodule ℝ E) : Prop :=
  let k := Fintype.card ι
  vol M (span ℝ (Set.range v)) = 1 ∧
  (∃ b : Basis ι ℤ (sect M (span ℝ (Set.range v))), ∀ i, (b i : E) = v i) ∧
  ∃ s : ι → ℝ, (∀ i, |s i| = 1) ∧
    gram ℝ (fun i => s i • v i) = scale k (wall k) • model ι (wall k) ∧
    ∀ c : ι → ℝ, (∑ i, c i • (s i • v i)) ∈ U ↔ ∑ i, c i = 0

/-- Only the non-strict side of the proposed bound needs analysis.
There, the trace comparison is tight and all the extremal data follow. -/
theorem Hyperplane.rigidity (h : Hyperplane M v U a) (hs : Normalized M)
    (le : Real.logb 2 a ≤ threshold (Fintype.card ι)) :
    Real.logb 2 a = threshold (Fintype.card ι) ∧ WallConfiguration M v U := by
  let k := Fintype.card ι
  have hk : 1 < k := h.dim
  have pk : 0 < k := lt_trans Nat.zero_lt_one hk
  let t := wall k
  let q := scale k t
  have pt : 0 < t := wall_pos hk
  have pq : 0 < q := scale_pos pt.le
  obtain ⟨w,s,sign,orient,len,det,one,sum,plane⟩ := h.signed_rigid hs
  have line := sq_le_wall hk h.positive le
  have upper (i : ι) : ‖w i‖ ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (len i) 2
  have lower : (k : ℝ) * (q * (1 + k*t)) ≤ (k : ℝ)^2 * ((a ^ (k-1))⁻¹)^2 := by
    rw [sq (k:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (normal_bound hk h.positive le) (by positivity)
  obtain ⟨matrix,unit,diag,total⟩ := signed_frame w pk pt.le pq (scale_det hk pt.le)
    one (fun i => (upper i).trans line) (lower.trans sum)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pk
  have exactLen : a ^ 2 = q * (1 + t) := line.antisymm ((diag i).symm.le.trans (upper i))
  obtain ⟨volume,basis⟩ := h.basis hs (det.symm.trans unit)
  refine ⟨(sq_eq_wall hk h.positive).mp exactLen,volume,basis,s,sign,?_,?_⟩
  · rw [← show w = fun i => s i • v i from funext orient]
    exact matrix
  · simpa only [orient] using plane (total.le.trans lower)

/-- CCXXX Proposition 4.2 in arbitrary rank k ≥ 2. -/
theorem Hyperplane.sharp (h : Hyperplane M v U a) (hs : Normalized M) :
    threshold (Fintype.card ι) ≤ Real.logb 2 a ∧
    (Real.logb 2 a = threshold (Fintype.card ι) → WallConfiguration M v U) := by
  rcases le_or_gt (Real.logb 2 a) (threshold (Fintype.card ι)) with le | gt
  · obtain ⟨eq,config⟩ := h.rigidity hs le
    exact ⟨eq.ge,fun _ => config⟩
  exact ⟨gt.le,fun eq => False.elim (gt.ne eq.symm)⟩

end Persistence.Adaptation
