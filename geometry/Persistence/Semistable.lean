import Persistence.Splice
import Persistence.Uniform

/-!
CCXXIX §§2 and 7. A projected block is semistable precisely when it
has no interior break. For necessity, minimize at the block mean
and take a minimizer of largest rank. Its first outgoing secant gives
a second support if the original chord was not supporting.
-/
noncomputable section
namespace Persistence
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V T : Submodule ℝ E} {m : ℕ} {s : ℝ}

/-- Mean slope criterion on all lifted rational sections of a block. -/
def BlockSemistable (M : Submodule ℤ E) (U V : Submodule ℝ E) : Prop :=
  ∀ T, Full M T → U < T → T ≤ V → slope M U V ≤ slope M U T

theorem block_support (hu : Full M U) (uv : U ≤ V) :
    BlockSemistable M U V ↔ Inside M U V U (slope M U V) := by
  constructor
  · intro test
    refine ⟨hu,le_rfl,uv,?_⟩
    intro T ht ut tv
    rcases ut.eq_or_lt with e|lt
    · rw [e]
    exact (slope_right lt _).mp (test T ht lt tv)
  · intro b T ht ut tv
    exact (slope_right ut _).mpr (b.best _ ht ut.le tv)

theorem chord_tie (M : Submodule ℤ E) (uv : U < V) :
    score M U (slope M U V) = score M V (slope M U V) :=
  le_antisymm ((slope_right uv _).mp le_rfl) ((slope_left uv _).mp le_rfl)

variable [DiscreteTopology M] [IsZLattice ℝ M]

/-- At every price an actual minimizer with no larger tied superspace
exists in the block. -/
theorem maximal_inside (hu : Full M U) (uv : U ≤ V) (s : ℝ) :
    ∃ T, Inside M U V T s ∧
      ∀ X, Full M X → T < X → X ≤ V → score M T s < score M X s := by
  let L := {T : Submodule ℝ E | Full M T ∧ U ≤ T ∧ T ≤ V ∧ score M T s ≤ score M U s}
  have fin : L.Finite := (finite_better U s).subset fun _ h => ⟨h.1,h.2.2.2⟩
  obtain ⟨A,ha,best⟩ := Set.exists_min_image L (fun T => score M T s) fin
    ⟨U,hu,le_rfl,uv,le_rfl⟩
  let D := {T : Submodule ℝ E | T ∈ L ∧ score M T s = score M A s}
  have sub : D ⊆ L := fun _ h => h.1
  obtain ⟨T,ht,maximal⟩ := Set.exists_max_image D dim (fin.subset sub) ⟨A,ha,rfl⟩
  have min : Inside M U V T s := by
    refine ⟨ht.1.1,ht.1.2.1,ht.1.2.2.1,?_⟩
    intro X hx ux xv
    rcases le_total (score M X s) (score M U s) with b|b
    · rw [ht.2]
      exact best X ⟨hx,ux,xv,b⟩
    exact ht.1.2.2.2.trans b
  refine ⟨T,min,?_⟩
  intro X hx tx xv
  have ux := min.lo.trans tx.le
  refine lt_of_le_of_ne (min.best X hx ux xv) ?_
  intro e
  exact (dim_strict tx).not_ge (maximal X
    ⟨⟨hx,ux,xv,e ▸ ht.1.2.2.2⟩,e.symm.trans ht.2⟩)

/-- The next price of contact with a larger section is attained.
Submodularity excludes any cheaper incomparable section. -/
theorem second_inside (hv : Full M V) (base : Inside M U V T s) (tv : T < V)
    (strict : ∀ X, Full M X → T < X → X ≤ V → score M T s < score M X s) :
    ∃ t, s < t ∧ Inside M U V T t := by
  let q := slope M T V
  let L := {X | Full M X ∧ T < X ∧ X ≤ V ∧ slope M T X ≤ q}
  have fin : L.Finite := (finite_better T q).subset fun _ h =>
    ⟨h.1,(slope_left h.2.1 q).mp h.2.2.2⟩
  obtain ⟨W,hw,best⟩ := Set.exists_min_image L (slope M T) fin ⟨V,hv,tv,le_rfl,le_rfl⟩
  let t := slope M T W
  have st : s < t := lt_of_not_ge (fun bad =>
    (strict W hw.1 hw.2.1 hw.2.2.1).not_ge ((slope_left hw.2.1 s).mp bad))
  have larger (X : Submodule ℝ E) (hx : Full M X) (tx : T ≤ X) (xv : X ≤ V) :
      score M T t ≤ score M X t := by
    rcases tx.eq_or_lt with e|lt
    · rw [e]
    apply (slope_right lt t).mp
    rcases le_total (slope M T X) q with b|b
    · exact best X ⟨hx,lt,xv,b⟩
    exact hw.2.2.2.trans b
  refine ⟨t,st,base.full,base.lo,base.hi,?_⟩
  intro X hx ux xv
  have low := price_shift (base.best _ (base.full.inf hx) (le_inf base.lo ux)
    (inf_le_right.trans xv)) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr st.le)
      (sub_nonpos.mpr (dim_mono inf_le_left)))
  have high := larger _ (base.full.sup hx) le_sup_left (sup_le tv.le xv)
  linarith [priced_submodular base.full hx t]

theorem block_inside_iff (hu : Full M U) (hv : Full M V) (uv : U < V) :
    BlockSemistable M U V ↔
      ∀ T, U < T → T < V → ¬ ∃ s t, s < t ∧ Inside M U V T s ∧ Inside M U V T t := by
  constructor
  · rintro sem T ut tv ⟨s,t,st,left,right⟩
    have low := left.best U hu le_rfl uv.le
    have high := right.best V hv uv.le le_rfl
    have h := ((block_support hu uv.le).mp sem).best T left.full ut.le tv.le
    have a := (slope_right ut _).mpr h
    have b := (slope_left ut _).mpr low
    rw [chord_tie M uv] at h
    have c := (slope_left tv _).mpr h
    have d := (slope_right tv _).mpr high
    exact st.not_ge (d.trans (c.trans (a.trans b)))
  · intro no
    apply (block_support hu uv.le).mpr
    obtain ⟨T,base,strict⟩ := maximal_inside hu uv.le (slope M U V)
    refine ⟨hu,le_rfl,uv.le,?_⟩
    intro X hx ux xv
    have e : score M U (slope M U V) ≤ score M T (slope M U V) := by
      rcases base.lo.eq_or_lt with eq|lt
      · rw [show T = U from eq.symm]
      rcases base.hi.eq_or_lt with eq|gt
      · rw [eq,chord_tie M uv]
      obtain ⟨t,st,next⟩ := second_inside hv base gt strict
      exact False.elim (no T lt gt ⟨_,_,st,base,next⟩)
    exact e.trans (base.best X hx ux xv)

theorem block_semistable_iff (hu : Full M U) (hv : Full M V) (uv : U < V) :
    BlockSemistable M U V ↔
      ∀ T, U < T → T < V → ¬ Vertex (quotient M U V) (block U T) := by
  rw [block_inside_iff hu hv uv]
  refine forall_congr' fun T => forall_congr' fun ut => forall_congr' fun tv => ?_
  simp only [Vertex,← projected_support hu ut.le tv.le]

theorem semistable_no_vertex :
    Semistable M ↔ ∀ T, ⊥ < T → T < ⊤ → ¬ Vertex M T := by
  rcases (bot_le : (⊥ : Submodule ℝ E) ≤ ⊤).eq_or_lt with e|lt
  · constructor
    · exact fun _ T h _ => False.elim (h.not_ge (le_top.trans e.ge))
    · exact fun _ T _ h => False.elim (h.not_ge (le_top.trans e.ge))
  have test := block_inside_iff (M := M) full_bot full_top lt
  have sem : Semistable M ↔ BlockSemistable M ⊥ ⊤ :=
    ⟨fun h T ht lo _ => h T ht lo,fun h T ht lo => h T ht lo le_top⟩
  have inside (T : Submodule ℝ E) (s : ℝ) :
      Inside M ⊥ ⊤ T s ↔ Supports M T s :=
    ⟨fun h => ⟨h.full,fun X hx => h.best X hx bot_le le_top⟩,
      fun h => ⟨h.1,bot_le,le_top,fun X hx _ _ => h.2 X hx⟩⟩
  rw [sem,test]
  simp only [inside,Vertex]

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem block_cross (uv : U < V) :
    BlockSemistable M U V ↔ ∀ T, Full M T → U < T → T < V →
      (cost M V - cost M U) * (dim T - dim U) ≤
        (cost M T - cost M U) * (dim V - dim U) := by
  constructor
  · intro test T ht ut tv
    exact (div_le_div_iff₀ (sub_pos.mpr (dim_strict uv))
      (sub_pos.mpr (dim_strict ut))).mp (test T ht ut tv.le)
  · intro test T ht ut tv
    rcases tv.eq_or_lt with e|lt
    · rw [e]
    exact (div_le_div_iff₀ (sub_pos.mpr (dim_strict uv))
      (sub_pos.mpr (dim_strict ut))).mpr (test T ht ut lt)

omit [IsZLattice ℝ M] in
theorem fixSection_block (ht : Full M T) (hv : Full M V)
    (ut : U ≤ T) (tv : T ≤ V) (hm : 0 < m) :
    cost (fixSection M T m) U = cost M U ∧
    cost (fixSection M T m) T = cost M T ∧
    cost (fixSection M T m) V = cost M V + Real.logb 2 m * (dim V - dim T) := by
  have d := fixSection_between M T hm
  have := discrete_sub d.upper
  have fixed (X : Submodule ℝ E) (xt : X ≤ T) : cost (fixSection M T m) X = cost M X := by
    have e : slice (fixSection M T m) X = slice M X := by
      ext x
      exact ⟨fun h => d.upper h,
        fun h => mem_sup_left (show x.val ∈ sect M T from ⟨h,xt x.2⟩)⟩
    rw [cost,vol,e]
    rfl
  have hi := (d.bounds ht hv tv).2
  have lo := compare (d.full.mp ht) (d.full.mp hv) tv (fun _ => d.full.mpr)
    (inv_pos.mpr (Nat.cast_pos.mpr hm)) (fun x hx => fixSection_projection M T hm x hx.1)
  rw [Real.logb_inv] at lo
  have e := fixed T le_rfl
  exact ⟨fixed U ut,e,by unfold dim at *; linarith⟩

omit [IsZLattice ℝ M] in
/-- Uniform semistability of the block on *global* intermediate lattices.
Necessity uses a global lattice fixing every tested section below T.
Sufficiency uses both quotient bounds on every such lattice. -/
theorem uniform_block (hu : Full M U) (hv : Full M V) (uv : U < V) (hm : 0 < m) :
    (∀ N, Between M N m → BlockSemistable N U V) ↔
      ∀ T, Full M T → U < T → T < V →
      (cost M V - cost M U + Real.logb 2 m * (dim V - dim T)) * (dim T - dim U) ≤
        (cost M T - cost M U) * (dim V - dim U) := by
  constructor
  · intro all T ht ut tv
    have d := fixSection_between M T hm
    have e := (block_cross uv).mp (all _ d) T (d.full.mp ht) ut tv
    obtain ⟨a,b,c⟩ := fixSection_block ht hv ut.le tv.le hm
    rw [a,b,c] at e
    linarith
  · intro test N d
    apply (block_cross uv).mpr
    intro T ht ut tv
    have k := d.full.mpr ht
    have a := (d.bounds hu k ut.le).1
    have b := (d.bounds k hv tv.le).2
    linarith only [test T k ut tv,
      mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (dim_mono tv.le)),
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (dim_mono ut.le))]

end Persistence
