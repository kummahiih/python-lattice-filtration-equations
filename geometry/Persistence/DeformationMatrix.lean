import Persistence.DeformationMinors
import Persistence.Threshold

/-!
For any integral frame the unnormalized Gram determinant is affine in
the parameter. At the second endpoint append the negative of the row
sum. This turns the frame into one avoiding every coordinate axis,
so the same integral minor estimate applies even to coordinate sections.
-/
noncomputable section
namespace Persistence.Deformation
open Matrix Finset
open scoped Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℝ} {t : ℝ}

def sums (A : Matrix ι κ ℝ) (j : κ) := ∑ i, A i j

def raw (A : Matrix ι κ ℝ) (t : ℝ) :=
  Aᵀ * A + (t • replicateCol Unit (sums A)) * replicateRow Unit (sums A)

def gain (A : Matrix ι κ ℝ) := sums A ⬝ᵥ (Aᵀ * A)⁻¹ *ᵥ sums A

theorem affine (inj : Function.Injective A.mulVec) (t : ℝ) :
    (raw A t).det = (Aᵀ * A).det * (1 + t * gain A) := by
  rw [raw,det_add_mul _ _ (isUnit_iff_ne_zero.mpr (frame_positive inj).det_pos.ne'),
    Matrix.mul_smul,Matrix.mul_assoc,det_unique (n := Unit),Matrix.add_apply,one_apply_eq,
    Matrix.smul_apply,smul_eq_mul]
  congr 3

theorem gain_strict (inj : Function.Injective A.mulVec) (ne : sums A ≠ 0) :
    0 < gain A := by
  simpa only [gain,star_trivial] using (frame_positive inj).inv.dotProduct_mulVec_pos ne

private theorem integral_det (inj : Function.Injective A.mulVec)
    (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) : 1 ≤ (Aᵀ * A).det := by
  choose f hf using integral
  let B : Matrix ι κ ℤ := Matrix.of f
  have eq : ((Bᵀ * B).det : ℝ) = (Aᵀ * A).det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [Matrix.mul_apply,B,hf]
  have pos : 0 < (Bᵀ * B).det := by
    have := (frame_positive inj).det_pos
    rw [← eq] at this
    exact_mod_cast this
  rw [← eq]
  exact_mod_cast (show 1 ≤ (Bᵀ * B).det by omega)

private def append (A : Matrix ι κ ℝ) : Matrix (Option ι) κ ℝ :=
  Matrix.of fun i j => i.elim (-sums A j) (fun k => A k j)

omit [Fintype κ] [DecidableEq κ] in
private theorem appended (A : Matrix ι κ ℝ) :
    (append A)ᵀ * append A = raw A 1 := by
  ext i j
  simp [raw,Matrix.mul_apply,Fintype.sum_option,append,sums,add_comm]

omit [DecidableEq κ] in
private theorem append_free [DecidableEq ι] (A : Matrix ι κ ℝ) (i : Option ι) (x : κ → ℝ) :
    append A *ᵥ x ≠ Pi.single i 1 := by
  intro h
  have z : ∑ k, (append A *ᵥ x) k = 0 := by
    simp only [Matrix.mulVec,dotProduct]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    simp [Fintype.sum_option,append,sums]
  simp [h,Pi.single_apply] at z

omit [DecidableEq κ] in
private theorem append_inj (inj : Function.Injective A.mulVec) :
    Function.Injective (append A).mulVec :=
  fun _ _ e => inj (funext fun i => congrFun e (some i))

theorem endpoint_bound (inj : Function.Injective A.mulVec)
    (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) :
    (Fintype.card κ:ℝ) + 1 ≤ (raw A 1).det := by
  classical
  rw [← appended]
  refine coordinate_free (append_inj inj) ?_ (append_free A)
  rintro (_|i) j
  · choose z hz using fun i => integral i j
    refine ⟨-∑ i, z i,?_⟩
    simp [append,sums,hz]
  exact integral i j

theorem raw_bound (inj : Function.Injective A.mulVec)
    (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 + (Fintype.card κ:ℝ) * t ≤ (raw A t).det := by
  have e := endpoint_bound inj integral
  rw [affine inj] at e ⊢
  linarith only [mul_le_mul_of_nonneg_left e ht,
    mul_le_mul_of_nonneg_left (integral_det inj integral) (sub_nonneg.mpr ht')]

theorem raw_free [DecidableEq ι] (inj : Function.Injective A.mulVec)
    (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) (no : ∀ i x, A *ᵥ x ≠ Pi.single i 1)
    (ht : 0 < t) :
    (Fintype.card κ:ℝ) + 1 ≤ (raw A t).det ∧
    ((raw A t).det = (Fintype.card κ:ℝ) + 1 → sums A = 0) := by
  have e := coordinate_free inj integral no
  rw [affine inj]
  by_cases z : sums A = 0
  · simp [gain,z,e]
  have h := mul_pos (frame_positive inj).det_pos (mul_pos ht (gain_strict inj z))
  constructor
  · linarith only [e,h]
  intro eq
  linarith only [eq,e,h]

end Persistence.Deformation
