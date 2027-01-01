import Persistence.Tetrahedron

/-! The four-way cost obstruction, CCXXX §5.1. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C W H : Submodule ℝ E}
    {x y z w : E}

def pairs4 (A B C D : Submodule ℝ E) :=
  A ⊓ B ⊔ B ⊓ C ⊔ C ⊓ D ⊔ D ⊓ A ⊔ A ⊓ C ⊔ B ⊓ D

theorem rotate4 (A B C D : Submodule ℝ E) : pairs4 B C D A = pairs4 A B C D := by
  unfold pairs4
  rw [inf_comm C A]
  simp only [sup_assoc,sup_left_comm,sup_comm]

theorem full4 (ha : Full M A) (hb : Full M B) (hc : Full M C) (hd : Full M D) :
    Full M (pairs4 A B C D) :=
  (((((ha.inf hb).sup (hb.inf hc)).sup (hc.inf hd)).sup (hd.inf ha)).sup
    (ha.inf hc)).sup (hb.inf hd)

theorem meet4 (test : C ⊓ (A ⊔ B) = C ⊓ A ⊔ C ⊓ B) (e : H = pairs4 A B C D) :
    (A ⊔ H ⊔ (B ⊔ H)) ⊓ (C ⊔ H) = H := by
  rw [show A ⊔ H ⊔ (B ⊔ H) = A ⊔ B ⊔ H by rw [sup_sup_sup_comm,sup_idem]]
  have r : C ⊓ D ≤ H := e.symm ▸ le_sup_right.trans
    (le_sup_left.trans (le_sup_left.trans le_sup_left))
  apply enlarge_meet _ _ inf_le_left r
  · rw [inf_comm,test,inf_comm C A,inf_comm C B,e]
    exact sup_le (le_sup_right.trans le_sup_left)
      (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans
        (le_sup_left.trans le_sup_left))))
  · refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left r _)
    rw [e,pairs4]
    exact sup_le (sup_le (sup_le (sup_le (sup_le
      (inf_le_left.trans (le_sup_left.trans le_sup_left))
      (inf_le_left.trans (le_sup_right.trans le_sup_left))) le_sup_right)
      (inf_le_right.trans (le_sup_left.trans le_sup_left)))
      (inf_le_left.trans (le_sup_left.trans le_sup_left)))
      (inf_le_left.trans (le_sup_right.trans le_sup_left))

theorem pair4 (t : (D ⊔ H ⊔ (A ⊔ H)) ⊓ (B ⊔ H) = H) :
    (A ⊔ H) ⊓ (B ⊔ H) = H :=
  le_antisymm ((inf_le_inf le_sup_right le_rfl).trans t.le) (le_inf le_sup_right le_sup_right)


theorem four_cost (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (hd : Full M D) (e : H = pairs4 A B C D) :
    cost M (A ⊔ H) + cost M (B ⊔ H) + cost M (C ⊔ H) + cost M (D ⊔ H) ≤
      cost M A + cost M B + cost M C + cost M D + 2 * cost M H := by
  let X := A ⊓ H ⊔ B ⊓ H
  let Y := C ⊓ H ⊔ D ⊓ H
  have hh : Full M H := e.symm ▸ full4 ha hb hc hd
  have ix : X ≤ H := sup_le inf_le_right inf_le_right
  have iy : Y ≤ H := sup_le inf_le_right inf_le_right
  have eq : A ⊓ H ⊓ (B ⊓ H) ⊔ C ⊓ H ⊓ (D ⊓ H) ⊔ X ⊓ Y = H := by
    refine le_antisymm (sup_le (sup_le (inf_le_left.trans inf_le_right)
      (inf_le_left.trans inf_le_right)) (inf_le_left.trans ix)) ?_
    have ab : A ⊓ B ≤ H := e.symm ▸ le_sup_left.trans (le_sup_left.trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have bc : B ⊓ C ≤ H := e.symm ▸ le_sup_right.trans (le_sup_left.trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    have cd : C ⊓ D ≤ H := e.symm ▸ le_sup_right.trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left))
    have da : D ⊓ A ≤ H := e.symm ▸ le_sup_right.trans (le_sup_left.trans le_sup_left)
    have ac : A ⊓ C ≤ H := e.symm ▸ le_sup_right.trans le_sup_left
    have bd : B ⊓ D ≤ H := e.symm ▸ le_sup_right
    conv_lhs => rw [e,pairs4]
    refine sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_
    · exact (le_inf (le_inf inf_le_left ab) (le_inf inf_le_right ab)).trans
        (le_sup_left.trans le_sup_left)
    · exact (le_inf ((le_inf inf_le_left bc).trans le_sup_right)
        ((le_inf inf_le_right bc).trans le_sup_left)).trans le_sup_right
    · exact (le_inf (le_inf inf_le_left cd) (le_inf inf_le_right cd)).trans
        (le_sup_right.trans le_sup_left)
    · exact (le_inf ((le_inf inf_le_right da).trans le_sup_left)
        ((le_inf inf_le_left da).trans le_sup_right)).trans le_sup_right
    · exact (le_inf ((le_inf inf_le_left ac).trans le_sup_left)
        ((le_inf inf_le_right ac).trans le_sup_left)).trans le_sup_right
    · exact (le_inf ((le_inf inf_le_left bd).trans le_sup_right)
        ((le_inf inf_le_right bd).trans le_sup_right)).trans le_sup_right
  have ex : X ⊔ Y = H := by
    refine le_antisymm (sup_le ix iy) (eq.ge.trans ?_)
    exact sup_le (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      (inf_le_left.trans (le_sup_left.trans le_sup_right))) (inf_le_left.trans le_sup_left)
  have a := ha.inf hh
  have b := hb.inf hh
  have c := hc.inf hh
  have d := hd.inf hh
  have hx : Full M X := a.sup b
  have hy : Full M Y := c.sup d
  have s := submodular hx hy
  have t := subadd h ((a.inf b).sup (c.inf d)) (hx.inf hy)
  rw [ex] at s
  rw [eq] at t
  linarith only [s,t,subadd h (a.inf b) (c.inf d),submodular a b,submodular c d,
    submodular ha hh,submodular hb hh,submodular hc hh,submodular hd hh]


theorem next_out (t : (C ⊔ H ⊔ (D ⊔ H)) ⊓ (A ⊔ H) = H)
    (hx : x ∈ A) (hz : z ∈ C) (hw : w ∈ D)
    (r : x + y + z + w = 0) (nx : x ∉ H) : y ∉ H := by
  intro hy
  have eq : x = -(y + z + w) := eq_neg_of_add_eq_zero_left (by rw [← r]; abel)
  apply nx
  rw [← t]
  refine ⟨?_,mem_sup_left hx⟩
  rw [eq,add_comm y z]
  exact neg_mem (add_mem_sup (add_mem_sup hz hy) (mem_sup_left hw))

theorem tetrahedron_relation (h : Normalized M)
    (ha : Full M A) (hb : Full M B) (hc : Full M C) (hd : Full M D)
    (abc : C ⊓ (A ⊔ B) = C ⊓ A ⊔ C ⊓ B)
    (bcd : D ⊓ (B ⊔ C) = D ⊓ B ⊔ D ⊓ C)
    (cda : A ⊓ (C ⊔ D) = A ⊓ C ⊔ A ⊓ D)
    (dab : B ⊓ (D ⊔ A) = B ⊓ D ⊔ B ⊓ A)
    (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C) (hw : w ∈ sect M D)
    (r : x + y + z + w = 0) (nx : x ∉ pairs4 A B C D) :
    4 * cThree ≤ cost M A + cost M B + cost M C + cost M D := by
  let H := pairs4 A B C D
  have hh : Full M H := full4 ha hb hc hd
  have t := meet4 abc (show H = pairs4 A B C D from rfl)
  have e := (rotate4 A B C D).symm
  have f := e.trans (rotate4 B C D A).symm
  have u := meet4 bcd e
  have v := meet4 cda f
  have s := meet4 dab (f.trans (rotate4 C D A B).symm)
  have ny := next_out (y := y) v hx.2 hz.2 hw.2 r nx
  have nz := next_out (y := z) s hy.2 hw.2 hx.2 (by rw [← r]; abel) ny
  have nw := next_out (y := w) t hz.2 hx.2 hy.2 (by rw [← r]; abel) nz
  have l := tetrahedron_loss h (ha.sup hh) (hb.sup hh) (hc.sup hh) (hd.sup hh)
    (pair4 s) (pair4 t) (pair4 u) (pair4 v) t u v s
    (x := x) (y := y) (z := z) (w := w) ⟨hx.1,mem_sup_left hx.2⟩ ⟨hy.1,mem_sup_left hy.2⟩
    ⟨hz.1,mem_sup_left hz.2⟩ ⟨hw.1,mem_sup_left hw.2⟩ r nx ny nz nw
  linarith only [l,four_cost h ha hb hc hd rfl,h.nonneg hh]


/-- Under the four cyclic triple tests, a failed single-versus-three
test costs at least four times the rank-three circuit constant. -/
theorem sharp_four (h : Normalized M)
    (ha : Full M A) (hb : Full M B) (hc : Full M C) (hd : Full M D)
    (abc : C ⊓ (A ⊔ B) = C ⊓ A ⊔ C ⊓ B)
    (bcd : D ⊓ (B ⊔ C) = D ⊓ B ⊔ D ⊓ C)
    (cda : A ⊓ (C ⊔ D) = A ⊓ C ⊔ A ⊓ D)
    (dab : B ⊓ (D ⊔ A) = B ⊓ D ⊔ B ⊓ A)
    (small : cost M A + cost M B + cost M C + cost M D < 4 * cThree) :
    A ⊓ (B ⊔ C ⊔ D) = A ⊓ B ⊔ A ⊓ C ⊔ A ⊓ D := by
  have bound : cost M B + cost M C + cost M D < 1 := by
    linarith [h.nonneg ha,constants.2.2]
  refine le_antisymm ((ha.inf ((hb.sup hc).sup hd)).ge.trans (span_le.mpr ?_))
    (sup_le (sup_le (inf_le_inf le_rfl (le_sup_left.trans le_sup_left))
      (inf_le_inf le_rfl (le_sup_right.trans le_sup_left))) (inf_le_inf le_rfl le_sup_right))
  intro x hx
  have px : (⟨x,hx.1⟩ : M) ∈ inside M (B ⊔ C ⊔ D) := hx.2.2
  rw [exact_join (hb.sup hc) hd (by
      linarith only [bound,subadd h hb hc,
        h.nonneg ((hb.sup hc).inf hd),h.nonneg ((hb.sup hc).sup hd)]),
    exact_join hb hc (by
      linarith only [bound,h.nonneg hd,h.nonneg (hb.inf hc),h.nonneg (hb.sup hc)])] at px
  obtain ⟨uv,huv,w,hw,e⟩ := mem_sup.mp px
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp huv
  have ey : u.val + v.val + w.val = x := congrArg Subtype.val e
  have xx : x ∈ pairs4 A B C D := by
    by_contra nx
    exact small.not_ge (tetrahedron_relation h ha hb hc hd abc bcd cda dab (x := x)
      (y := -u.val) (z := -v.val) (w := -w.val) ⟨hx.1,hx.2.1⟩ ⟨M.neg_mem u.2,B.neg_mem hu⟩
      ⟨M.neg_mem v.2,C.neg_mem hv⟩ ⟨M.neg_mem w.2,D.neg_mem hw⟩ (by rw [← ey]; abel) nx)
  let R := A ⊓ B ⊔ A ⊓ C ⊔ A ⊓ D
  let S := B ⊓ C ⊔ C ⊓ D ⊔ B ⊓ D
  have eq : pairs4 A B C D = S ⊔ R := by
    unfold pairs4 S R
    rw [inf_comm D A]
    simp only [sup_assoc,sup_left_comm,sup_comm]
  have sub : S ≤ C ⊔ D := sup_le (sup_le (inf_le_right.trans le_sup_left)
    (inf_le_left.trans le_sup_left)) (inf_le_right.trans le_sup_right)
  have xm : x ∈ A ⊓ pairs4 A B C D := ⟨hx.2.1,xx⟩
  rw [eq,← inf_sup_assoc_of_le S (show R ≤ A from
    sup_le (sup_le inf_le_left inf_le_left) inf_le_left)] at xm
  have p : A ⊓ S ≤ R := (inf_le_inf le_rfl sub).trans
    (cda.le.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  exact (sup_le p le_rfl) xm

end Persistence.Adaptation
