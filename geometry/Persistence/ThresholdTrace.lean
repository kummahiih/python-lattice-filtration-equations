import Persistence.Hyperplane
import Persistence.TraceRigidity

/-!
The scalar frame inequality from CCXXX Proposition 4.2. Rescale just
the normal direction to optimize the trace-determinant inequality.
-/
noncomputable section
namespace Persistence.Adaptation
open Matrix Submodule Module Finset
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → E} {n : E}

/-- Scaling one normal direction by c multiplies the Gram determinant
by c². The unit vector must belong to the span, which can be proper. -/
theorem normal_rescale (inside : n ∈ span ℝ (Set.range v)) (hn : ‖n‖ = 1) (c : ℝ) :
    let w := fun i => v i + ((c - 1) * ⟪n,v i⟫) • n
    (gram ℝ w).det = (gram ℝ v).det * c ^ 2 ∧
    (gram ℝ w).trace = ∑ i, ‖v i‖ ^ 2 + (c ^ 2 - 1) * ∑ i, ⟪n,v i⟫ ^ 2 := by
  intro w
  have one : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have dot (i j : ι) :
      gram ℝ w i j = gram ℝ v i j + (c ^ 2 - 1) * ⟪n,v i⟫ * ⟪n,v j⟫ := by
    unfold w
    rw [gram_apply,gram_apply,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm n (v i),one]
    ring
  refine ⟨?_,?_⟩
  · obtain ⟨z,hz⟩ := (mem_span_range_iff_exists_fun ℝ).mp inside
    let x := fun i => (c^2-1)*⟪n,v i⟫
    have sm (i : ι) : ∑ j, gram ℝ v i j * z j = ⟪n,v i⟫ := by
      conv_rhs => lhs; rw [← hz]
      simp only [gram_apply,inner_sum,real_inner_smul_right,real_inner_comm (v i),mul_comm]
    have mat : gram ℝ w = gram ℝ v * (1 + replicateCol Unit z * replicateRow Unit x) := by
      rw [Matrix.mul_add, Matrix.mul_one,← Matrix.mul_assoc]
      ext i j
      rw [dot,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.mul_apply]
      simp only [replicateCol_apply,replicateRow_apply,sm,x]
      ring
    have val : x ⬝ᵥ z = c^2-1 := by
      have h := congrArg (fun y => ⟪n,y⟫) hz
      simp only [inner_sum,real_inner_smul_right,one] at h
      rw [dotProduct]
      simp only [x,mul_assoc,← mul_sum]
      conv_rhs => rw [← mul_one (c^2-1)]; rhs; rw [← h]
      simp only [mul_comm]
    rw [mat,det_mul,det_one_add_replicateCol_mul_replicateRow,val,add_sub_cancel]
  · simp only [Matrix.trace,diag_apply,dot,gram_apply,real_inner_self_eq_norm_sq,
      sum_add_distrib,Finset.mul_sum,sq,mul_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U : Submodule ℝ E} {a : ℝ}

/-- The two inequalities for the normal entry of the frame operator in
Proposition 4.2, valid also when the family spans only a proper section. -/
theorem Hyperplane.trace_bound (h : Hyperplane M v U a) (hs : Normalized M) :
    ∃ n ∈ span ℝ (Set.range v), n ∈ Uᗮ ∧ ‖n‖=1 ∧
      let k := Fintype.card ι
      let x := ∑ i, ⟪n,v i⟫ ^ 2
      (k:ℝ) * ((a ^ (k-1))⁻¹)^2 ≤ x ∧
      x + ((k:ℝ)-1) * x ^ (-((k:ℝ)-1)⁻¹) ≤ k * a^2 := by
  obtain ⟨n,inside,ortho,one,low⟩ := h.normal hs
  refine ⟨n,inside,ortho,one,?_⟩
  intro k x
  have hk : 1 < k := h.dim
  have pk : 0 < k := by omega
  have ha := h.positive
  have lower : (k : ℝ) * ((a ^ (k-1))⁻¹)^2 ≤ x := by
    have le (i : ι) : ((a ^ (k-1))⁻¹)^2 ≤ ⟪n,v i⟫^2 := by
      rw [← sq_abs ⟪n,v i⟫]
      exact pow_le_pow_left₀ (by positivity) (low i) 2
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => le i)
  have px : 0 < x := lt_of_lt_of_le (by positivity) lower
  refine ⟨lower,?_⟩
  let q := x ^ (-((k:ℝ)-1)⁻¹)
  have pq : 0 < q := Real.rpow_pos_of_pos px _
  have qpow : q^k = q/x := by
    have aux : q^(k-1) = x⁻¹ := by
      unfold q
      rw [Real.rpow_neg px.le, inv_pow, ← Nat.cast_one (R:=ℝ),
        ← Nat.cast_sub (show 1 ≤ k by omega),Real.rpow_inv_natCast_pow px.le (by omega)]
    calc q^k = q^(k-1) * q := by rw [← pow_succ,Nat.sub_add_cancel pk]
         _ = q/x := by rw [aux,div_eq_mul_inv,mul_comm]
  let c := Real.sqrt (q/x)
  have csq : c^2 = q/x := Real.sq_sqrt (by positivity)
  let w := fun i => v i + ((c - 1) * ⟪n,v i⟫) • n
  obtain ⟨det,tr⟩ := normal_rescale inside one c
  have d : q^k ≤ (gram ℝ w).det := by
    change (gram ℝ w).det = _ at det
    rw [det, csq, qpow]
    exact le_mul_of_one_le_left (by positivity) (h.det hs)
  have lo : k*q ≤ (gram ℝ w).trace := by
    rcases le_or_gt ((gram ℝ w).trace) (k*q) with htr|htr
    · have eq := Deformation.trace_rigid (posSemidef_gram ℝ w) pk pq d htr
      rw [eq]; simp [Matrix.trace,k]
    exact htr.le
  have hi : ∑ i, ‖v i‖ ^2 ≤ (k:ℝ)*a^2 := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.len i) 2)
  change x + ((k:ℝ)-1)*q ≤ k*a^2
  change (gram ℝ w).trace = (∑ i, ‖v i‖ ^ 2) + (c^2 - 1)*x at tr
  rw [tr,csq,sub_mul,div_mul_cancel₀ _ px.ne'] at lo
  linarith only [lo,hi]

end Persistence.Adaptation
