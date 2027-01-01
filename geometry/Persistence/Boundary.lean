import Persistence.Splice

/-! Any finite sequence of proposed cuts. The tests use only the two
projected lattices at each boundary, with independent support prices. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
variable {U V W T : Submodule ℝ E} {s t : ℝ} {vs : List (Submodule ℝ E)}

theorem Inside.glue (l : Inside M U V T s) (r : Inside M V W V s) :
    Inside M U W T s := by
  refine ⟨l.full,l.lo,l.hi.trans r.hi,fun X hx ux xw => ?_⟩
  have a := l.best _ (r.full.inf hx) (le_inf (l.lo.trans l.hi) ux) inf_le_left
  have b := r.best _ (r.full.sup hx) le_sup_left (sup_le r.hi xw)
  linarith [priced_submodular r.full hx s]

theorem Inside.paste (l : Inside M U V V s) (r : Inside M V W T s) :
    Inside M U W T s := by
  refine ⟨r.full,l.lo.trans r.lo,r.hi,fun X hx ux xw => ?_⟩
  have a := l.best _ (l.full.inf hx) (le_inf l.lo ux) inf_le_left
  have b := r.best _ (l.full.sup hx) le_sup_left (sup_le (r.lo.trans r.hi) xw)
  linarith [priced_submodular l.full hx s]

theorem Inside.raise (l : Inside M U V V s) (h : s ≤ t) : Inside M U V V t :=
  ⟨l.full,l.lo,le_rfl,fun X hx ux xv => price_shift (l.best X hx ux xv)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (dim_mono xv)))⟩

theorem Inside.lower (l : Inside M U V U s) (h : t ≤ s) : Inside M U V U t :=
  ⟨l.full,le_rfl,l.hi,fun X hx ux xv => price_shift (l.best X hx ux xv)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (dim_mono ux)))⟩

theorem Inside.order (l : Inside M U V U s) (r : Inside M U V V t) (h : U < V) :
    s ≤ t :=
  ((slope_right h s).mpr (l.best V r.full h.le le_rfl)).trans
    ((slope_left h t).mpr (r.best U l.full le_rfl h.le))

/-- U,V are the first two spans. The last is required to be the ambient space. -/
inductive Cuts (M : Submodule ℤ E) :
    Submodule ℝ E → Submodule ℝ E → List (Submodule ℝ E) → Prop
  | last {U : Submodule ℝ E} (hu : Full M U) (uv : U < ⊤) : Cuts M U ⊤ []
  | next {U V W : Submodule ℝ E} {vs : List (Submodule ℝ E)} (hu : Full M U) (uv : U < V) (rest : Cuts M V W vs) : Cuts M U V (W :: vs)

def Boundary (M : Submodule ℤ E) (U V W : Submodule ℝ E) : Prop :=
  ∃ a b : ℝ, a < b ∧ Supports (quotient M U V) (block U V) a ∧
    Supports (quotient M V W) (block V V) b

def Checks (M : Submodule ℤ E) (U V : Submodule ℝ E) : List (Submodule ℝ E) → Prop
  | [] => True
  | W :: tail => Boundary M U V W ∧ Checks M V W tail

theorem Cuts.pair (c : Cuts M U V vs) : Full M U ∧ U < V ∧ Full M V := by
  induction c with
  | last h l => exact ⟨h,l,full_top⟩
  | next h l _ ih => exact ⟨h,l,ih.1⟩

theorem Cuts.start (c : Cuts M U V vs) (ok : Checks M U V vs) (x : Inside M U V U s) :
    Inside M U ⊤ U s := by
  induction c with
  | last => exact x
  | @next U V W tail hu uv c ih =>
    obtain ⟨⟨a,b,ab,l,r⟩,ok⟩ := ok
    have left := (projected_support hu uv.le le_rfl).mpr l
    have right := (projected_support c.pair.1 le_rfl c.pair.2.1.le).mpr r
    exact x.glue (ih ok (right.lower ((x.order left uv).trans ab.le)))

theorem vertex_top : Vertex M ⊤ := by
  rcases (bot_le : (⊥ : Submodule ℝ E) ≤ ⊤).eq_or_lt with e|h
  · have all : ∀ s, Supports M ⊤ s := by
      intro s
      exact ⟨full_top,fun X _ => by rw [show X = ⊤ from le_antisymm le_top (e.ge.trans bot_le)]⟩
    exact ⟨0,1,zero_lt_one,all _,all _⟩
  obtain ⟨_,_,_,_,high⟩ := incoming_attained (M := M) h
  have all : ∀ s, incoming M ⊤ ≤ s → Supports M ⊤ s := by
    refine fun s u => ⟨full_top,fun X hx => ?_⟩
    rcases (le_top : X ≤ ⊤).eq_or_lt with e|l
    · rw [e]
    exact (slope_left l _).mp ((high _ hx l).trans u)
  exact ⟨incoming M ⊤,incoming M ⊤ + 1,lt_add_one _,all _ le_rfl,all _ (le_add_of_nonneg_right zero_le_one)⟩

theorem vertex_bot : Vertex M ⊥ := by
  rcases (bot_le : (⊥ : Submodule ℝ E) ≤ ⊤).eq_or_lt with e|h
  · rw [e]; exact vertex_top
  obtain ⟨_,_,_,_,low⟩ := outgoing_attained (M := M) h
  have all : ∀ s, s ≤ outgoing M ⊥ → Supports M ⊥ s := by
    refine fun s u => ⟨full_bot,fun X hx => ?_⟩
    rcases (bot_le : ⊥ ≤ X).eq_or_lt with e|l
    · rw [e]
    exact (slope_right l _).mp (u.trans (low _ hx l))
  exact ⟨outgoing M ⊥ - 1,outgoing M ⊥,by linarith,all _ (by linarith),all _ le_rfl⟩

theorem Cuts.check_iff (c : Cuts M U V vs)
    (prior : ∀ s, Inside M U V V s → Inside M ⊥ V V s) :
    Checks M U V vs ↔ ∀ X ∈ V :: vs, Vertex M X := by
  induction c with
  | last => simp [Checks,vertex_top]
  | @next U V W tail hu uv c ih =>
    have vw := c.pair.2.1
    have hv := c.pair.1
    have work : Boundary M U V W ↔ ∃ a b : ℝ,
        a < b ∧ Inside M U V V a ∧ Inside M V W V b := by
      simp only [Boundary,projected_support hu uv.le le_rfl,projected_support hv le_rfl vw.le]
    have more : Boundary M U V W → ∀ s, Inside M V W W s → Inside M ⊥ W W s := by
      intro bd q z
      obtain ⟨a,b,ab,l,r⟩ := work.mp bd
      exact ((prior a l).raise (ab.le.trans (r.order z vw))).paste z
    rw [Checks,List.forall_mem_cons]
    constructor
    · rintro ⟨bd,ok⟩
      refine ⟨?_,(ih (more bd)).mp ok⟩
      obtain ⟨a,b,ab,l,r⟩ := work.mp bd
      have p := prior a l
      have q := c.start ok r
      exact ⟨a,b,ab,⟨hv,fun X hx => (p.glue (q.lower ab.le)).best X hx bot_le le_top⟩,
        ⟨hv,fun X hx => ((p.raise ab.le).glue q).best X hx bot_le le_top⟩⟩
    · rintro ⟨⟨a,b,ab,p,q⟩,ok⟩
      have bd := work.mpr ⟨a,b,ab,⟨hv,uv.le,le_rfl,fun X hx _ _ => p.2 X hx⟩,
        ⟨hv,le_rfl,vw.le,fun X hx _ _ => q.2 X hx⟩⟩
      exact ⟨bd,(ih (more bd)).mpr ok⟩

theorem boundary_tests (c : Cuts M ⊥ V vs) :
    Checks M ⊥ V vs ↔ ∀ X ∈ V :: vs, Vertex M X := c.check_iff (fun _ z => z)


/-- The canonical spans of the projected solver, pulled back to E.
Including every proposed endpoint makes the converse test meaningful. -/
def Rebuilt (M : Submodule ℤ E) (U V : Submodule ℝ E) :
    List (Submodule ℝ E) → Submodule ℝ E → Prop
  | [], T => T = U ∨ T = V ∨ U < T ∧ T < V ∧ Vertex (quotient M U V) (block U T)
  | W :: tail, T => T = U ∨ (U < T ∧ T < V ∧ Vertex (quotient M U V) (block U T)) ∨
    Rebuilt M V W tail T

theorem Cuts.contains (c : Cuts M U V vs) (mem : T ∈ U :: V :: vs) :
    Rebuilt M U V vs T := by
  induction c with
  | last =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    exact mem.imp_right Or.inl
  | next _ _ _ ih =>
    rw [List.mem_cons] at mem
    exact mem.imp_right (fun k => Or.inr (ih k))

theorem Cuts.rebuild (c : Cuts M U V vs) (ok : ∀ X ∈ U :: V :: vs, Vertex M X) :
    Rebuilt M U V vs T ↔ U ≤ T ∧ Vertex M T := by
  induction c with
  | @last U hu uv =>
    have u := ok U (by simp)
    rw [Rebuilt]
    constructor
    · rintro (rfl|rfl|⟨a,b,z⟩)
      · exact ⟨le_rfl,u⟩
      · exact ⟨le_top,vertex_top⟩
      exact ⟨a.le,(splice u vertex_top a.le b.le).mpr z⟩
    · rintro ⟨a,x⟩
      rcases a.eq_or_lt with e|l
      · exact Or.inl e.symm
      rcases (le_top : T ≤ ⊤).eq_or_lt with e|r
      · exact Or.inr (Or.inl e)
      exact Or.inr (Or.inr ⟨l,r,(splice u vertex_top a r.le).mp x⟩)
  | @next U V W tail hu uv c ih =>
    rw [List.forall_mem_cons] at ok
    have u := ok.1
    have v := ok.2 V (by simp)
    rw [Rebuilt,ih ok.2]
    constructor
    · rintro (rfl|⟨a,b,z⟩|⟨a,z⟩)
      · exact ⟨le_rfl,u⟩
      · exact ⟨a.le,(splice u v a.le b.le).mpr z⟩
      exact ⟨uv.le.trans a,z⟩
    · rintro ⟨a,x⟩
      rcases a.eq_or_lt with e|l
      · exact Or.inl e.symm
      rcases x.chain v with r|k
      · rcases r.eq_or_lt with e|r'
        · exact Or.inr (Or.inr ⟨e.ge,x⟩)
        exact Or.inr (Or.inl ⟨l,r',(splice u v a r).mp x⟩)
      exact Or.inr (Or.inr ⟨k,x⟩)

theorem reconstruction (c : Cuts M ⊥ V vs) :
    (∀ T, Rebuilt M ⊥ V vs T ↔ Vertex M T) ↔ Checks M ⊥ V vs := by
  rw [boundary_tests c]
  constructor
  · intro eq X hx
    exact (eq X).mp (c.contains (List.mem_cons_of_mem _ hx))
  · intro ok T
    have k : ∀ X ∈ ⊥ :: V :: vs, Vertex M X := by
      rw [List.forall_mem_cons]
      exact ⟨vertex_bot,ok⟩
    simpa using c.rebuild (T := T) k

end Persistence
