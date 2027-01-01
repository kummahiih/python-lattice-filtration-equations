import Persistence.Angles

/-! Sharp threshold for three sections. We use a single integral relation
modulo the pair intersections. Its three projected vectors lie in a plane,
even when the space of relations has larger dimension. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C W H : Submodule ℝ E}
    {x y z w : E}

def cTwo : ℝ := Real.logb 2 (4/3) / 4
def cThree : ℝ := Real.logb 2 (27/16) / 6

theorem constants : 0 < cTwo ∧ 6 * cTwo / 5 < cThree ∧ 6 * cThree < 1 := by
  have b : (1:ℝ) < 2 := by norm_num
  have p := Real.logb_pos b (show (1:ℝ) < 4/3 by norm_num)
  have l := Real.logb_lt_logb b (show (0:ℝ) < (4/3)^9 by norm_num)
    (show (4/3:ℝ)^9 < (27/16)^5 by norm_num)
  rw [Real.logb_pow,Real.logb_pow] at l
  have r := Real.logb_lt_logb b (show (0:ℝ) < 27/16 by norm_num)
    (show (27/16:ℝ) < 2 by norm_num)
  rw [Real.logb_self_eq_one b] at r
  norm_num at l
  unfold cTwo cThree
  constructor
  · linarith
  constructor <;> linarith

/-- Supporting line for log, used at the average of the normalized minors. -/
theorem log_tangent {a t : ℝ} (pa : 0 < a) (pt : 0 < t) :
    Real.logb 2 a - Real.logb 2 t ≤ (a/t-1) / Real.log 2 := by
  rw [Real.logb,Real.logb,← sub_div,← Real.log_div pa.ne' pt.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos pa pt))
    (Real.log_pos (by norm_num)).le

def area (x y : E) : ℝ := ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫^2
def sineSq (x y : E) := area x y / (‖x‖^2 * ‖y‖^2)

theorem area_lower (hx : x ∈ U) (nx : x ≠ 0) (y : E) :
    ‖x‖ ^ 2 * ‖proj U y‖ ^ 2 ≤ area x y := by
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (proj_len U ((‖x‖ ^ 2 : ℝ) • y - ⟪x,y⟫ • x)) 2
  rw [map_sub,proj_smul,proj_smul,proj_zero.mpr hx,smul_zero,sub_zero,
    norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x y,norm_smul,norm_smul,norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs] at b
  simp only [mul_pow,sq_abs] at b
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr nx) 2)
  unfold area
  linarith

theorem volume_pair (ha : Full M A) (hb : Full M B) (ab : A ⊓ B = H)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (nx : x ∉ H) (ny : y ∉ H) :
    0 < area (proj H x) (proj H y) ∧
    2 * (cost M H + cost M (A ⊔ B) - cost M A - cost M B) ≤
      Real.logb 2 (area (proj H x) (proj H y)) - 2 * Real.logb 2 ‖proj H x‖ -
      2 * Real.logb 2 ‖proj H y‖ := by
  subst H
  have na : y ∉ A := fun h => ny ⟨h,hy.2⟩
  have q := defect_projection ha hb hy na
  have px : 0 < ‖proj (A ⊓ B) x‖ := norm_pos_iff.mpr (mt proj_zero.mp nx)
  have py : 0 < ‖proj A y‖ := norm_pos_iff.mpr (mt proj_zero.mp na)
  have ix : proj (A ⊓ B) x ∈ A :=
    A.sub_mem hx.2 ((A ⊓ B).starProjection_apply_mem x).1
  have b := area_lower ix (mt proj_zero.mp nx) (proj (A ⊓ B) y)
  rw [proj_comp inf_le_left] at b
  have p := mul_pos (pow_pos px 2) (pow_pos py 2)
  refine ⟨p.trans_le b,?_⟩
  have l := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) p (p.trans_le b)).mpr b
  rw [Real.logb_mul (pow_pos px 2).ne' (pow_pos py 2).ne',Real.logb_pow,Real.logb_pow] at l
  push_cast at l
  linarith


private theorem schur_sum {a b c : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) :
    (4 * a * b - (c-a-b)^2) * (a + b + c) ≤ 9 * a * b * c := by
  have aux (u v t : ℝ) (p : 0 ≤ t) (tu : t ≤ u) (tv : t ≤ v) :
      0 ≤ (u-v)^2 * (u+v-t) + t * (u-t) * (v-t) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg p (by linarith)) (by linarith))
  rcases le_total a b with h|h
  · rcases le_total a c with g|g
    · linarith only [aux b c a pa h g]
    linarith only [aux a b c pc g (g.trans h)]
  rcases le_total b c with g|g
  · linarith only [aux a c b pb h g]
  linarith only [aux a b c pc (g.trans h) g]

theorem area_eq (r : x + y + z = 0) :
    4 * area x y = 4 * ‖x‖^2 * ‖y‖^2 - (‖z‖^2 - ‖x‖^2 - ‖y‖^2)^2 := by
  have eq : ‖z‖^2 - ‖x‖^2 - ‖y‖^2 = 2 * ⟪x,y⟫ := by
    have e : x + y = -z := eq_neg_of_add_eq_zero_left r
    have n := norm_add_sq_real x y
    rw [e,norm_neg] at n
    linarith
  rw [eq,area]
  ring

theorem frame_three (r : x + y + z = 0) (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) :
    sineSq x y + sineSq y z + sineSq z x ≤ 9/4 := by
  have px := norm_pos_iff.mpr nx
  have py := norm_pos_iff.mpr ny
  have pz := norm_pos_iff.mpr nz
  have a := area_eq r
  have b := area_eq (show y + z + x = 0 by rw [← r]; abel)
  have c := area_eq (show z + x + y = 0 by rw [← r]; abel)
  have e : area y z = area x y := by linarith only [a,b]
  have f : area z x = area x y := by linarith only [a,c]
  unfold sineSq
  rw [e,f]
  field_simp
  have h := schur_sum (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) (sq_nonneg ‖z‖)
  rw [← a] at h
  linarith only [h]

theorem sine_cost (ha : Full M A) (hb : Full M B) (ab : A ⊓ B = H)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (nx : x ∉ H) (ny : y ∉ H) :
    0 < sineSq (proj H x) (proj H y) ∧
    2 * (cost M H + cost M (A ⊔ B) - cost M A - cost M B) ≤
      Real.logb 2 (sineSq (proj H x) (proj H y)) := by
  obtain ⟨p,h⟩ := volume_pair ha hb ab hx hy nx ny
  have px : 0 < ‖proj H x‖ := norm_pos_iff.mpr (mt proj_zero.mp nx)
  have py : 0 < ‖proj H y‖ := norm_pos_iff.mpr (mt proj_zero.mp ny)
  unfold sineSq
  refine ⟨by positivity,?_⟩
  rw [Real.logb_div p.ne' (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow]
  push_cast
  linarith


end Persistence.Adaptation
