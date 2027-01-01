import Persistence.SharpTriple
import Persistence.GramLoss

/-! Four-way obstruction from a single relation. Three directions of the
relation already detect the volume loss on each deletion. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C W H : Submodule ℝ E}
    {x y z w : E}

theorem log_four {a b c d : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (bound : a + b + c + d ≤ 64/27) :
    Real.logb 2 a + Real.logb 2 b + Real.logb 2 c + Real.logb 2 d ≤ -24 * cThree := by
  have p : (0:ℝ) < 16/27 := by norm_num
  have e : Real.logb 2 (16/27) = -6 * cThree := by
    rw [show (16:ℝ)/27 = (27/16:ℝ)⁻¹ by norm_num,Real.logb_inv,cThree]
    ring
  have q := add_le_add (add_le_add (add_le_add (log_tangent pa p) (log_tangent pb p))
    (log_tangent pc p)) (log_tangent pd p)
  rw [← add_div,← add_div,← add_div] at q
  have l := q.trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Real.log_pos (by norm_num)).le)
  linarith

def minor3 (x y z : E) := gram3 x y z / (‖x‖^2 * ‖y‖^2 * ‖z‖^2)

theorem minor_loss (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (ab : A ⊓ B = H) (abc : (A ⊔ B) ⊓ C = H)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C)
    (nx : x ∉ H) (ny : y ∉ H) (nz : z ∉ H) :
    0 < minor3 (proj H x) (proj H y) (proj H z) ∧
    2 * (2 * cost M H - cost M A - cost M B - cost M C) ≤
      Real.logb 2 (minor3 (proj H x) (proj H y) (proj H z)) := by
  obtain ⟨p,b⟩ := volume_pair ha hb ab hx hy nx ny
  have hm : H ≤ A ⊔ B := (show H ≤ A by rw [← ab]; exact inf_le_left).trans le_sup_left
  have nx' : 0 < ‖proj H x‖ := norm_pos_iff.mpr (mt proj_zero.mp nx)
  have ny' : 0 < ‖proj H y‖ := norm_pos_iff.mpr (mt proj_zero.mp ny)
  have nz' : 0 < ‖proj H z‖ := norm_pos_iff.mpr (mt proj_zero.mp nz)
  have n : z ∉ A ⊔ B := fun m => nz (abc ▸ show z ∈ (A ⊔ B) ⊓ C from ⟨m,hz.2⟩)
  have pz : 0 < ‖proj (A ⊔ B) z‖ := norm_pos_iff.mpr (mt proj_zero.mp n)
  have q := defect_projection (ha.sup hb) hc hz n
  rw [abc] at q
  have ix : proj H x ∈ A ⊔ B :=
    (A ⊔ B).sub_mem (mem_sup_left hx.2) (hm (H.starProjection_apply_mem x))
  have iy : proj H y ∈ A ⊔ B :=
    (A ⊔ B).sub_mem (mem_sup_right hy.2) (hm (H.starProjection_apply_mem y))
  have g := gram_lower ix iy p (proj H z)
  rw [proj_comp hm] at g
  have u := mul_pos p (pow_pos pz 2)
  have v := u.trans_le g
  have lg := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) u v).mpr g
  rw [Real.logb_mul p.ne' (pow_pos pz 2).ne',Real.logb_pow] at lg
  unfold minor3
  refine ⟨by positivity,?_⟩
  rw [Real.logb_div v.ne' (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow]
  push_cast at lg ⊢
  linarith only [lg,b,q,h.nonneg ((ha.sup hb).sup hc)]

theorem tetrahedron_loss (h : Normalized M)
    (ha : Full M A) (hb : Full M B) (hc : Full M C) (hd : Full M D)
    (ab : A ⊓ B = H) (bc : B ⊓ C = H) (cd : C ⊓ D = H) (da : D ⊓ A = H)
    (abc : (A ⊔ B) ⊓ C = H) (bcd : (B ⊔ C) ⊓ D = H)
    (cda : (C ⊔ D) ⊓ A = H) (dab : (D ⊔ A) ⊓ B = H)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C) (hw : w ∈ sect M D)
    (r : x + y + z + w = 0) (nx : x ∉ H) (ny : y ∉ H) (nz : z ∉ H) (nw : w ∉ H) :
    4 * cThree + 8/3 * cost M H ≤ cost M A + cost M B + cost M C + cost M D := by
  obtain ⟨a,p⟩ := minor_loss h ha hb hc ab abc hx hy hz nx ny nz
  obtain ⟨b,q⟩ := minor_loss h hb hc hd bc bcd hy hz hw ny nz nw
  obtain ⟨c,s⟩ := minor_loss h hc hd ha cd cda hz hw hx nz nw nx
  obtain ⟨d,t⟩ := minor_loss h hd ha hb da dab hw hx hy nw nx ny
  have e := congrArg (proj H) r
  rw [map_add,map_add,map_add,map_zero] at e
  have l := log_four a b c d (frame_four e (mt proj_zero.mp nx)
    (mt proj_zero.mp ny) (mt proj_zero.mp nz) (mt proj_zero.mp nw))
  linarith only [l,p,q,s,t]

end Persistence.Adaptation
