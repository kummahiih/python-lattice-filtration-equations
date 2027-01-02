import Persistence.SmithOptimization
import Persistence.SmithPlacement

/-!
CCXXIX Theorem 3.2. Optimize over the old quotients below the cut and
the old sections above it. For each rank the Smith adjustment is constant,
so the two extrema range directly over spans of all admissible ranks.
The cut need not have been a vertex of the original lattice.
-/
noncomputable section
namespace Persistence.Smith
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V : Submodule ℝ E} {d : ℕ} {t : Fin d → ℝ}

def aStar (M : Submodule ℤ E) (t : Fin d → ℝ) (V : Submodule ℝ E) :=
  sSup ((fun U => upperMean M t U V) '' {U | Full M U ∧ U < V})

def bStar (M : Submodule ℤ E) (t : Fin d → ℝ) (V : Submodule ℝ E) :=
  sInf ((lowerMean M t V) '' {W | Full M W ∧ V < W})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Over.valid (o : Over M N t) (h : Factors t) :
    ∃ (_ : DiscreteTopology N), IsZLattice ℝ N := by
  obtain ⟨b,_,rfl⟩ := o
  exact full_lattice b h.pos

variable [DiscreteTopology M] [IsZLattice ℝ M]

theorem aStar_attained (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (t : Fin d → ℝ) (lo : ⊥ < V) :
    ∃ U, Full M U ∧ U < V ∧ upperMean M t U V = aStar M t V ∧
      ∀ T, Full M T → T < V → upperMean M t T V ≤ aStar M t V := by
  obtain ⟨U,hu,uv,mx⟩ := upper_attained M t lo
  have eq : aStar M t V = upperMean M t U V := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨U,⟨hu,uv⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,tv⟩,rfl⟩
    exact mx T ht tv
  exact ⟨U,hu,uv,eq.symm,by rw [eq]; exact mx⟩

theorem bStar_attained (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (t : Fin d → ℝ) (hi : V < ⊤) :
    ∃ W, Full M W ∧ V < W ∧ lowerMean M t V W = bStar M t V ∧
      ∀ T, Full M T → V < T → bStar M t V ≤ lowerMean M t V T := by
  obtain ⟨W,hw,vw,mn⟩ := lower_attained M t hi
  have eq : bStar M t V = lowerMean M t V W := by
    apply IsLeast.csInf_eq
    refine ⟨⟨W,⟨hw,vw⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,vt⟩,rfl⟩
    exact mn T ht vt
  exact ⟨W,hw,vw,eq.symm,by rw [eq]; exact mn⟩

theorem Over.secant (o : Over M N t) (h : Factors t) (hu : Full M U) (hv : Full M V)
    (uv : U < V) :
    lowerMean M t U V ≤ slope N U V ∧ slope N U V ≤ upperMean M t U V := by
  obtain ⟨disc,lat⟩ := o.valid h
  obtain ⟨low,high⟩ := subquotient o h hu hv uv
  have pos := sub_pos.mpr (dim_strict uv)
  unfold lowerMean upperMean slope
  rw [← add_div,← add_div,div_le_div_iff_of_pos_right pos,div_le_div_iff_of_pos_right pos]
  constructor <;> linarith

theorem Over.endpoints (o : Over M N t) (h : Factors t) (hv : Full M V)
    (lo : ⊥ < V) (hi : V < ⊤) :
    Full N V ∧ incoming N V ≤ aStar M t V ∧ bStar M t V ≤ outgoing N V := by
  obtain ⟨disc,lat⟩ := o.valid h
  have rank := finrank_lt_finrank_of_lt (lo.trans_le le_top)
  rw [finrank_bot,finrank_top,o.rank] at rank
  let i : Fin d := ⟨0,rank⟩
  obtain ⟨X,hx,xv,ex,_⟩ := incoming_attained (M:=N) lo
  obtain ⟨Y,hy,vy,ey,_⟩ := outgoing_attained (M:=N) hi
  have oldX := (o.full h i).mpr hx
  have oldY := (o.full h i).mpr hy
  obtain ⟨_,_,_,_,mx⟩ := aStar_attained M t lo
  obtain ⟨_,_,_,_,mn⟩ := bStar_attained M t hi
  rw [← ex,← ey]
  exact ⟨(o.full h i).mp hv,(o.secant h oldX hv xv).2.trans (mx X oldX xv),
    (mn Y oldY vy).trans (o.secant h hv oldY vy).1⟩

/-- One basis simultaneously realizes the largest incoming and smallest
outgoing slope, even if the common weak interval is empty. -/
theorem simultaneous (size : finrank ℝ E = d) (h : Factors t)
    (hv : Full M V) (lo : ⊥ < V) (hi : V < ⊤) :
    ∃ N, Over M N t ∧ incoming N V = aStar M t V ∧ outgoing N V = bStar M t V := by
  obtain ⟨U,hu,uv,ea,_⟩ := aStar_attained M t lo
  obtain ⟨W,hw,vw,eb,_⟩ := bStar_attained M t hi
  obtain ⟨N,o,left,right⟩ := placement size h hu hv hw uv vw
  obtain ⟨disc,lat⟩ := o.valid h
  obtain ⟨_,a,b⟩ := o.endpoints h hv lo hi
  have pos := finrank_lt_finrank_of_lt (lo.trans_le le_top)
  rw [finrank_bot,finrank_top,size] at pos
  let i : Fin d := ⟨0,pos⟩
  obtain ⟨_,_,_,_,mx⟩ := incoming_attained (M:=N) lo
  obtain ⟨_,_,_,_,mn⟩ := outgoing_attained (M:=N) hi
  exact ⟨N,o,le_antisymm a ((left.trans ea).ge.trans (mx U ((o.full h i).mp hu) uv)),
    le_antisymm ((mn W ((o.full h i).mp hw) vw).trans (right.trans eb).le) b⟩

/-- Theorem 3.2, over all placements. The minimum width is signed.
Endpoint ties give weak support but destroy strict exposure. -/
theorem orbit (size : finrank ℝ E = d) (h : Factors t)
    (hv : Full M V) (lo : ⊥ < V) (hi : V < ⊤) :
    (∃ N, Over M N t ∧ incoming N V = aStar M t V ∧ outgoing N V = bStar M t V) ∧
    IsLeast {x | ∃ N, Over M N t ∧ outgoing N V - incoming N V = x}
      (bStar M t V - aStar M t V) ∧
    (∀ q, ((∀ N, Over M N t → Supports N V q) ↔ aStar M t V ≤ q ∧ q ≤ bStar M t V) ∧
      ((∀ N, Over M N t → Exposes N V q) ↔ aStar M t V < q ∧ q < bStar M t V)) ∧
    ((∀ N, Over M N t → Vertex N V) ↔ aStar M t V < bStar M t V) := by
  obtain ⟨N,o,a,b⟩ := simultaneous size h hv lo hi
  obtain ⟨disc,lat⟩ := o.valid h
  have full := (o.endpoints h hv lo hi).1
  refine ⟨⟨N,o,a,b⟩,⟨⟨N,o,by rw [a,b]⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨L,placed,rfl⟩
    obtain ⟨_,l,r⟩ := placed.endpoints h hv lo hi
    exact sub_le_sub r l
  · intro q
    constructor
    · constructor
      · intro all
        simpa only [a,b] using (separator full lo hi q).mp (all N o)
      rintro ⟨x,y⟩ L placed
      obtain ⟨discL,latL⟩ := placed.valid h
      obtain ⟨rat,l,r⟩ := placed.endpoints h hv lo hi
      exact (separator rat lo hi q).mpr ⟨l.trans x,y.trans r⟩
    constructor
    · intro all
      simpa only [a,b] using (strict_separator full lo hi q).mp (all N o)
    rintro ⟨x,y⟩ L placed
    obtain ⟨discL,latL⟩ := placed.valid h
    obtain ⟨rat,l,r⟩ := placed.endpoints h hv lo hi
    exact (strict_separator rat lo hi q).mpr ⟨l.trans_lt x,y.trans_le r⟩
  constructor
  · intro all
    simpa only [a,b] using (vertex_iff full lo hi).mp (all N o)
  intro lt L placed
  obtain ⟨discL,latL⟩ := placed.valid h
  obtain ⟨rat,l,r⟩ := placed.endpoints h hv lo hi
  exact (vertex_iff rat lo hi).mpr ((l.trans_lt lt).trans_le r)

end Persistence.Smith
