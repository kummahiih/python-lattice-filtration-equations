import Persistence.Triangle

/-! A strengthened total cost bound for non-distributive triples. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C W H : Submodule ℝ E}
    {x y z w : E}

theorem log_three {a b c : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (bound : a + b + c ≤ 9/4) :
    Real.logb 2 a + Real.logb 2 b + Real.logb 2 c ≤ -12 * cTwo := by
  have p : (0:ℝ) < 3/4 := by norm_num
  have e : Real.logb 2 (3/4) = -4 * cTwo := by
    rw [show (3:ℝ)/4 = (4/3:ℝ)⁻¹ by norm_num,Real.logb_inv,cTwo]
    ring
  have q := add_le_add (add_le_add (log_tangent pa p) (log_tangent pb p)) (log_tangent pc p)
  rw [← add_div,← add_div] at q
  have l := q.trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (Real.log_pos (by norm_num)).le)
  linarith

theorem triangle_loss (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (ab : A ⊓ B = H) (bc : B ⊓ C = H) (ca : C ⊓ A = H)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C)
    (r : x + y + z = 0) (nx : x ∉ H) :
    3 * cTwo + 3/2 * cost M H ≤ cost M A + cost M B + cost M C := by
  have ny : y ∉ H := by
    intro hy'
    have m : x ∈ C := by
      have n := C.sub_mem (C.neg_mem hz.2) ((show H ≤ C from bc ▸ inf_le_right) hy')
      rw [← eq_neg_of_add_eq_zero_left r, add_sub_cancel_right] at n
      exact n
    exact nx (ca ▸ show x ∈ C ⊓ A from ⟨m,hx.2⟩)
  have nz : z ∉ H := by
    intro hz'
    have m : x ∈ B := by
      have n := B.sub_mem (B.neg_mem ((show H ≤ B from bc ▸ inf_le_left) hz')) hy.2
      rw [← eq_neg_of_add_eq_zero_left r, add_sub_cancel_right] at n
      exact n
    exact nx (ab ▸ show x ∈ A ⊓ B from ⟨hx.2,m⟩)
  obtain ⟨a,p⟩ := sine_cost ha hb ab hx hy nx ny
  obtain ⟨b,q⟩ := sine_cost hb hc bc hy hz ny nz
  obtain ⟨c,t⟩ := sine_cost hc ha ca hz hx nz nx
  have s := congrArg (proj H) r
  rw [map_add,map_add,map_zero] at s
  have l := log_three a b c (frame_three s (mt proj_zero.mp nx) (mt proj_zero.mp ny)
    (mt proj_zero.mp nz))
  linarith only [l,p,q,t,h.nonneg (ha.sup hb),h.nonneg (hb.sup hc),h.nonneg (hc.sup ha)]

theorem subadd (h : Normalized M) (ha : Full M A) (hb : Full M B) :
    cost M (A ⊔ B) ≤ cost M A + cost M B := by
  linarith only [submodular ha hb,h.nonneg (ha.inf hb)]

def pairs3 (A B C : Submodule ℝ E) := A ⊓ B ⊔ B ⊓ C ⊔ C ⊓ A


theorem three_cost (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (e : H = pairs3 A B C) :
    cost M (A ⊔ H) + cost M (B ⊔ H) + cost M (C ⊔ H) + cost M (A ⊓ B) / 2 ≤
      cost M A + cost M B + cost M C + 3/2 * cost M H := by
  have hh : Full M H := e.symm ▸ ((ha.inf hb).sup (hb.inf hc)).sup (hc.inf ha)
  have l : A ⊓ B ≤ H := e.symm ▸ le_sup_left.trans le_sup_left
  have m : B ⊓ C ≤ H := e.symm ▸ le_sup_right.trans le_sup_left
  have n : C ⊓ A ≤ H := e.symm ▸ le_sup_right
  have ab : A ⊓ H ⊔ B ⊓ H = H := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
    conv_lhs => rw [e,pairs3]
    exact sup_le (sup_le ((le_inf inf_le_left l).trans le_sup_left)
      ((le_inf inf_le_left m).trans le_sup_right)) ((le_inf inf_le_right n).trans le_sup_left)
  have eq : A ⊓ H ⊓ (B ⊓ H) = A ⊓ B := le_antisymm
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
    (le_inf (le_inf inf_le_left l) (le_inf inf_le_right l))
  have rest : A ⊓ B ⊔ C ⊓ H = H := by
    refine le_antisymm (sup_le l inf_le_right) ?_
    conv_lhs => rw [e,pairs3]
    exact sup_le (sup_le le_sup_left ((le_inf inf_le_right m).trans le_sup_right))
      ((le_inf inf_le_left n).trans le_sup_right)
  have a := submodular (ha.inf hh) (hb.inf hh)
  have b := subadd h (ha.inf hb) (hc.inf hh)
  rw [eq,ab] at a
  rw [rest] at b
  linarith only [a,b,h.nonneg (hc.inf hh),submodular ha hh,submodular hb hh,submodular hc hh]


/-- A useful modular identity for the common enlargement by pair intersections. -/
theorem enlarge_meet {R : Submodule ℝ E} (ab : A ⊓ B ≤ H)
    (er : A ⊔ H = A ⊔ R) (rb : R ≤ B) (rh : R ≤ H) :
    (A ⊔ H) ⊓ (B ⊔ H) = H := by
  rw [← inf_sup_assoc_of_le B (show H ≤ A ⊔ H from le_sup_right),er,
    sup_comm A R,sup_inf_assoc_of_le A rb]
  exact sup_eq_right.mpr (sup_le rh ab)

theorem meet3 (A B C : Submodule ℝ E) :
    (A ⊔ pairs3 A B C) ⊓ (B ⊔ pairs3 A B C) = pairs3 A B C := by
  have r : B ⊓ C ≤ pairs3 A B C := le_sup_right.trans le_sup_left
  apply enlarge_meet (le_sup_left.trans le_sup_left) _ inf_le_left r
  exact le_antisymm (sup_le le_sup_left (sup_le (sup_le
    (inf_le_left.trans le_sup_left) le_sup_right) (inf_le_right.trans le_sup_left)))
    (sup_le_sup_left r _)

theorem pairs_rotate (A B C : Submodule ℝ E) : pairs3 B C A = pairs3 A B C := by
  unfold pairs3; ac_rfl

theorem triangle_relation (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C)
    (rel : x + y + z = 0) (nx : x ∉ pairs3 A B C) :
    3 * cTwo + cost M (A ⊓ B) / 2 ≤ cost M A + cost M B + cost M C := by
  let H := pairs3 A B C
  have hh : Full M H := ((ha.inf hb).sup (hb.inf hc)).sup (hc.inf ha)
  have bc := meet3 B C A
  have ca := meet3 C A B
  rw [pairs_rotate A B C] at bc
  rw [pairs_rotate B C A,pairs_rotate A B C] at ca
  have k := triangle_loss h (ha.sup hh) (hb.sup hh) (hc.sup hh) (meet3 A B C) bc ca
    (x := x) (y := y) (z := z) ⟨hx.1,mem_sup_left hx.2⟩ ⟨hy.1,mem_sup_left hy.2⟩
    ⟨hz.1,mem_sup_left hz.2⟩ rel nx
  linarith only [k,three_cost h ha hb hc rfl]

theorem relation3 (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (small : cost M A + cost M B + cost M C < 1)
    (fail : A ⊓ (B ⊔ C) ≠ A ⊓ B ⊔ A ⊓ C) :
    ∃ x ∈ sect M A, ∃ y ∈ sect M B, ∃ z ∈ sect M C,
      x + y + z = 0 ∧ x ∉ pairs3 A B C ∧ y ∉ pairs3 A B C ∧ z ∉ pairs3 A B C := by
  by_contra bad
  refine fail (le_antisymm ((ha.inf (hb.sup hc)).ge.trans (span_le.mpr ?_))
    (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)))
  intro x hx
  have px : (⟨x,hx.1⟩ : M) ∈ inside M (B ⊔ C) := hx.2.2
  rw [exact_join hb hc (by
    linarith [h.nonneg ha,h.nonneg (hb.inf hc),h.nonneg (hb.sup hc)])] at px
  obtain ⟨u,hu,v,hv,e⟩ := mem_sup.mp px
  have ey : u.val + v.val = x := congrArg Subtype.val e
  let H := pairs3 A B C
  have ca := meet3 C A B
  rw [pairs_rotate B C A,pairs_rotate A B C] at ca
  have xx : x ∈ H := by
    by_contra nx
    refine bad ⟨x,⟨hx.1,hx.2.1⟩,-u.val,⟨M.neg_mem u.2,B.neg_mem hu⟩,-v.val,
      ⟨M.neg_mem v.2,C.neg_mem hv⟩,by rw [← ey]; abel,nx,?_,?_⟩
    · intro a
      apply nx
      unfold H
      rw [← ca]
      refine ⟨?_,mem_sup_left hx.2.1⟩
      rw [← ey,add_comm]
      exact add_mem_sup hv (neg_mem_iff.mp a)
    · intro a
      apply nx
      unfold H
      rw [← meet3 A B C]
      refine ⟨mem_sup_left hx.2.1,?_⟩
      rw [← ey]
      exact add_mem_sup hu (neg_mem_iff.mp a)
  have eq : H = B ⊓ C ⊔ (A ⊓ B ⊔ A ⊓ C) := by
    unfold H pairs3; rw [inf_comm C A,sup_comm (A ⊓ B) (B ⊓ C),sup_assoc]
  have xm : x ∈ A ⊓ H := ⟨hx.2.1,xx⟩
  rw [eq,← inf_sup_assoc_of_le (B ⊓ C) (show A ⊓ B ⊔ A ⊓ C ≤ A from
    sup_le inf_le_left inf_le_left)] at xm
  exact (show A ⊓ (B ⊓ C) ⊔ (A ⊓ B ⊔ A ⊓ C) ≤ A ⊓ B ⊔ A ⊓ C from
    sup_le ((inf_le_inf le_rfl inf_le_left).trans le_sup_left) le_rfl) xm


/-- Any of the three pairwise intersections can be charged, even
when the failed distribution test uses the other two spaces. -/
theorem triple_penalty (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (fail : A ⊓ (B ⊔ C) ≠ A ⊓ B ⊔ A ⊓ C) :
    3 * cTwo + cost M (A ⊓ B) / 2 ≤ cost M A + cost M B + cost M C ∧
    3 * cTwo + cost M (B ⊓ C) / 2 ≤ cost M A + cost M B + cost M C ∧
    3 * cTwo + cost M (C ⊓ A) / 2 ≤ cost M A + cost M B + cost M C := by
  by_cases small : cost M A + cost M B + cost M C < 1
  · obtain ⟨x,hx,y,hy,z,hz,r,nx,ny,nz⟩ := relation3 h ha hb hc small fail
    have ry : y + z + x = 0 := by rw [← r]; abel
    have rz : z + x + y = 0 := by rw [← r]; abel
    have q := triangle_relation h hb hc ha hy hz hx ry (by rw [pairs_rotate A B C]; exact ny)
    have t := triangle_relation h hc ha hb hz hx hy rz (by
      rw [pairs_rotate B C A,pairs_rotate A B C]; exact nz)
    exact ⟨triangle_relation h ha hb hc hx hy hz r nx,by linarith,by linarith⟩
  have b := constants
  refine ⟨?_,?_,?_⟩
  · linarith [submodular ha hb,h.nonneg (ha.sup hb),h.nonneg hc,b.2.1,b.2.2,b.1]
  · linarith [submodular hb hc,h.nonneg (hb.sup hc),h.nonneg ha,b.2.1,b.2.2,b.1]
  · linarith [submodular hc ha,h.nonneg (hc.sup ha),h.nonneg hb,b.2.1,b.2.2,b.1]

theorem sharp_triple (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (small : cost M A + cost M B + cost M C < 3 * cTwo) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  by_contra fail
  linarith [(triple_penalty h ha hb hc fail).1,h.nonneg (ha.inf hb)]

end Persistence.Adaptation
