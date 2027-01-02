import Persistence.Circuit

/-!
CCXXX §4. In the signed coefficient coordinates compare against the
inverse of the rank-one model. The trace bound after this change of
metric captures both the length and the normal constraint. The equality
case of AM–GM determines the entire Gram matrix.
-/
noncomputable section
namespace Persistence.Deformation
open Matrix Finset
open scoped Matrix RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q t : ℝ}

/-- The equality case includes the determinant. No nonsingularity of
the positive semidefinite matrix needs to be assumed separately. -/
theorem trace_rigid {G : Matrix ι ι ℝ} (pos : G.PosSemidef)
    (hk : 0 < Fintype.card ι) (hq : 0 < q)
    (det : q ^ Fintype.card ι ≤ G.det) (tr : G.trace ≤ Fintype.card ι * q) :
    G = q • (1 : Matrix ι ι ℝ) := by
  let k := Fintype.card ι
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  let l := pos.isHermitian.eigenvalues
  have nn : ∀ i, 0 ≤ l i := pos.eigenvalues_nonneg
  have pd : G.det = ∏ i, l i := pos.isHermitian.det_eq_prod_eigenvalues
  have st : G.trace = ∑ i, l i := pos.isHermitian.trace_eq_sum_eigenvalues
  let w := fun _ : ι => (k : ℝ)⁻¹
  have wt : ∀ i ∈ univ, 0 ≤ w i := by intros; exact inv_nonneg.mpr pk.le
  have sw : ∑ i, w i = 1 := by simp [w, ← show k = Fintype.card ι from rfl, pk.ne']
  have am := Real.geom_mean_le_arith_mean_weighted univ w l wt sw (fun i _ => nn i)
  have low : q ≤ ∏ i, l i ^ w i := by
    unfold w
    rw [Real.finsetProd_rpow _ _ (fun i _ => nn i), ← pd]
    exact (Real.pow_rpow_inv_natCast hq.le hk.ne').symm.le.trans
      (Real.rpow_le_rpow (by positivity) det (by positivity))
  have high : ∑ i, w i * l i ≤ q := by
    unfold w
    rw [← mul_sum, ← st, inv_mul_le_iff₀ pk]
    exact tr
  have eq := am.antisymm (high.trans low)
  have val := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' univ w l wt sw
    (fun i _ => nn i)).mp eq
  have all : l = fun _ => q := funext fun i =>
    (val i (mem_univ i) (inv_ne_zero pk.ne')).trans (high.antisymm (low.trans am))
  let A : Matrix ι ι ℝ := pos.isHermitian.eigenvectorUnitary
  have g : G = A * diagonal l * Aᴴ := pos.isHermitian.spectral_theorem
  have a : A * Aᴴ = 1 := Unitary.coe_mul_star_self pos.isHermitian.eigenvectorUnitary
  have diag : diagonal l = q • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp [all,diagonal_apply,one_apply]
  rw [g,diag,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,a]

/-- Matrix with constant entries one. -/
def onesMatrix (ι : Type) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- The unnormalized deformation on coefficient space. -/
def model (ι : Type) [DecidableEq ι] (t : ℝ) : Matrix ι ι ℝ :=
  1 + t • onesMatrix ι

theorem model_det (t : ℝ) : (model ι t).det = 1 + Fintype.card ι * t := by
  have e : t • onesMatrix ι =
      replicateCol Unit (fun _ : ι => t) * replicateRow Unit (fun _ : ι => (1:ℝ)) := by
    ext i j
    simp [onesMatrix,Matrix.mul_apply]
  rw [model,e,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem model_mul (x y : ℝ) :
    model ι x * model ι y = model ι (x + y + Fintype.card ι * x * y) := by
  have jj : onesMatrix ι * onesMatrix ι = (Fintype.card ι : ℝ) • onesMatrix ι := by
    ext i j
    simp [onesMatrix,Matrix.mul_apply]
  rw [model,model,model,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,jj,smul_smul,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem inv_factor (ht : 0 ≤ t) :
    ∃ B : Matrix ι ι ℝ, Bᴴ = B ∧
      B * B = model ι (-(t / (1 + Fintype.card ι * t))) := by
  let k : ℝ := Fintype.card ι
  let d := t / (1 + k*t)
  have kn : 0 ≤ k := by unfold k; positivity
  have p : 0 < 1 + k*t := by positivity
  have dp : 0 < 1 - k*d := by
    rw [show 1 - k*d = (1 + k*t)⁻¹ by unfold d; field_simp; ring]
    exact inv_pos.mpr p
  let r := Real.sqrt (1 - k*d)
  have pr : 0 < 1 + r := by unfold r; positivity
  have sq : r^2 = 1 - k*d := Real.sq_sqrt dp.le
  refine ⟨model ι (-(d / (1+r))),?_,?_⟩
  · ext i j
    simp [model,onesMatrix,Matrix.one_apply,eq_comm]
  rw [model_mul]
  congr 1
  change -(d / (1+r)) + -(d / (1+r)) + k * -(d / (1+r)) * -(d / (1+r)) = -d
  field_simp
  nlinarith only [congrArg (fun z => d*z) sq]

/-- A sharp trace bound for a positive semidefinite Gram matrix after
an arbitrary nonnegative rank-one tilt. -/
theorem tilted_rigid {G : Matrix ι ι ℝ} (pos : G.PosSemidef)
    (hk : 0 < Fintype.card ι) (ht : 0 ≤ t) (hq : 0 < q)
    (unit : q ^ Fintype.card ι * (1 + Fintype.card ι * t) = 1)
    (det : 1 ≤ G.det)
    (tr : (model ι (-(t / (1 + Fintype.card ι * t))) * G).trace ≤ Fintype.card ι * q) :
    G = q • model ι t := by
  obtain ⟨B,sym,fac⟩ := inv_factor (ι := ι) ht
  have inv : B * B * model ι t = 1 := by
    rw [fac,model_mul]
    have p : 0 < 1 + (Fintype.card ι : ℝ)*t := by positivity
    rw [show -(t / (1 + Fintype.card ι * t)) + t +
      Fintype.card ι * -(t / (1 + Fintype.card ι * t)) * t = 0 by field_simp; ring]
    simp [model]
  have detB : B.det * B.det = q ^ Fintype.card ι := by
    have e := congrArg Matrix.det inv
    rw [det_mul,det_mul,model_det,det_one] at e
    exact mul_right_cancel₀ (by positivity : 1 + (Fintype.card ι : ℝ)*t ≠ 0) (e.trans unit.symm)
  have ps := pos.mul_mul_conjTranspose_same B
  rw [sym] at ps
  have tr' : (B * G * B).trace ≤ Fintype.card ι * q := by
    rwa [trace_mul_cycle,fac]
  have det' : q ^ Fintype.card ι ≤ (B * G * B).det := by
    rw [det_mul,det_mul,mul_right_comm,detB]
    exact le_mul_of_one_le_right (by positivity) det
  have eq := trace_rigid ps hk hq det' tr'
  have b : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (detB.trans_ne (by positivity))))
  apply b.mul_right_inj.mp
  rw [Matrix.mul_smul]
  calc
    B * G = B * G * (B * B * model ι t) := by rw [inv,Matrix.mul_one]
    _ = q • (B * model ι t) := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq, Matrix.smul_mul,Matrix.one_mul,
        Matrix.smul_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subtracted term is the actual energy in the all-ones direction. -/
theorem tilted_trace (w : ι → E) (d : ℝ) :
    (model ι (-d) * gram ℝ w).trace = ∑ i, ‖w i‖ ^ 2 - d * ‖∑ i, w i‖ ^ 2 := by
  have f : (onesMatrix ι * gram ℝ w).trace = ‖∑ i, w i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sum]
    simp [Matrix.trace, Matrix.mul_apply, onesMatrix, sum_inner]
  rw [model,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,trace_add,trace_smul,
    f,smul_eq_mul,neg_mul, ← sub_eq_add_neg]
  simp [Matrix.trace]

/-- Simultaneous upper bounds on lengths and a lower bound on
the signed sum force the model when the determinant is at least one.
The resulting signed sum and every diagonal are exact. -/
theorem signed_frame (w : ι → E) (hk : 0 < Fintype.card ι)
    (ht : 0 ≤ t) (hq : 0 < q)
    (unit : q ^ Fintype.card ι * (1 + Fintype.card ι * t) = 1)
    (det : 1 ≤ (gram ℝ w).det) (len : ∀ i, ‖w i‖ ^ 2 ≤ q * (1+t))
    (low : Fintype.card ι * (q * (1 + Fintype.card ι * t)) ≤ ‖∑ i, w i‖^2) :
    gram ℝ w = q • model ι t ∧ (gram ℝ w).det = 1 ∧
      (∀ i, ‖w i‖^2 = q * (1+t)) ∧
      ‖∑ i, w i‖^2 = Fintype.card ι * (q * (1 + Fintype.card ι * t)) := by
  have sum : ∑ i, ‖w i‖^2 ≤ Fintype.card ι * (q * (1+t)) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => len i)
  have p : 0 < 1 + (Fintype.card ι : ℝ)*t := by positivity
  have eq : gram ℝ w = q • model ι t := by
    apply tilted_rigid (posSemidef_gram ℝ w) hk ht hq unit det
    rw [tilted_trace]
    refine (sub_le_sub sum (mul_le_mul_of_nonneg_left low
      (div_nonneg ht p.le))).trans_eq ?_
    field_simp
    ring
  refine ⟨eq,?_,?_,?_⟩
  · rw [eq,det_smul,model_det,unit]
  · intro i
    rw [← real_inner_self_eq_norm_sq,← gram_apply,eq]
    simp [model,onesMatrix]
  · rw [← real_inner_self_eq_norm_sq,inner_sum]
    have e (i : ι) : ⟪∑ j, w j,w i⟫ = q * (1 + Fintype.card ι * t) := by
      rw [sum_inner]
      simp only [← gram_apply,eq,Matrix.smul_apply,model,Matrix.add_apply,onesMatrix,
        Matrix.of_apply,smul_eq_mul, Matrix.one_apply, mul_one, ← mul_sum, sum_add_distrib]
      simp
    simp [e]

end Persistence.Deformation
