import Persistence.Endpoints

/-!
CCXXIX §§2 and 5. The boundary test for a flag indexed by `Fin (d+1)`.
The blocks are indexed by `Fin d`. In particular the empty list of blocks
is permitted when the ambient space is zero.
-/
noncomputable section
namespace Persistence
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {d : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem indexed_cuts (F : Fin (d+2) → Submodule ℝ E)
    (mono : StrictMono F) (last : F (Fin.last (d+1)) = ⊤) (full : ∀ i, Full M (F i)) :
    Cuts M (F 0) (F (0 : Fin (d+1)).succ) (List.ofFn fun i : Fin d => F i.succ.succ) := by
  induction d with
  | zero =>
    have h : F 0 < F (Fin.last 1) := mono (by decide)
    change Cuts M (F 0) (F (Fin.last 1)) []
    rw [last] at h ⊢
    exact .last (full _) h
  | succ d ih =>
    rw [List.ofFn_succ]
    exact .next (full _) (mono (show 0 < 1 from Nat.zero_lt_succ 0))
      (ih (fun i => F i.succ) (fun _ _ lt => mono (Fin.succ_lt_succ_iff.mpr lt))
        last (fun i => full i.succ))

private theorem indexed_pass (F : Fin (d+2) → Submodule ℝ E) :
    Pass M (F 0) (F (0 : Fin (d+1)).succ) (List.ofFn fun i : Fin d => F i.succ.succ) ↔
    ∀ i j : Fin (d+1), j.val = i.val + 1 →
      lastSlope M (F i.castSucc) (F i.succ) < firstSlope M (F j.castSucc) (F j.succ) := by
  induction d with
  | zero =>
    rw [List.ofFn_zero,Pass]
    exact iff_of_true trivial (fun i j e => by omega)
  | succ d ih =>
    rw [List.ofFn_succ,Pass,ih (fun i => F i.succ)]
    constructor
    · rintro ⟨first,tail⟩ i j e
      cases i using Fin.cases with
      | zero =>
        have hj : j = (0 : Fin (d+1)).succ := Fin.ext e
        subst j
        exact first
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.noConfusion (show 0 = i.val.succ.succ from e))
        | succ j => exact tail i j (Nat.succ.inj e)
    · intro all
      exact ⟨all 0 (0 : Fin (d+1)).succ rfl,fun i j e => all i.succ j.succ (congrArg Nat.succ e)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem indexed_blocks (P : Submodule ℝ E → Submodule ℝ E → Prop)
    (F : Fin (d+2) → Submodule ℝ E) :
    EveryBlock P (F 0) (F (0 : Fin (d+1)).succ) (List.ofFn fun i : Fin d => F i.succ.succ) ↔
    ∀ i : Fin (d+1), P (F i.castSucc) (F i.succ) := by
  induction d with
  | zero =>
    rw [List.ofFn_zero,EveryBlock,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    rfl
  | succ d ih =>
    rw [List.ofFn_succ,EveryBlock,ih (fun i => F i.succ),Fin.forall_fin_succ (n := d+1)]
    rfl

variable [DiscreteTopology M] [IsZLattice ℝ M]

/-- Every proposed span survives precisely when adjacent projected
blocks have strictly separated last and first slopes. -/
theorem indexed_boundary_tests (F : Fin (d+1) → Submodule ℝ E)
    (mono : StrictMono F) (zero : F 0 = ⊥) (last : F (Fin.last d) = ⊤)
    (full : ∀ i, Full M (F i)) :
    (∀ k, Vertex M (F k)) ↔ ∀ i j : Fin d, j.val = i.val + 1 →
      lastSlope M (F i.castSucc) (F i.succ) < firstSlope M (F j.castSucc) (F j.succ) := by
  cases d with
  | zero =>
    simp only [Fin.forall_fin_succ,zero,vertex_bot,Fin.forall_fin_zero,and_true]
  | succ d =>
    have c := indexed_cuts F mono last full
    rw [zero] at c
    rw [← indexed_pass F,zero,← c.passes,boundary_tests c,Fin.forall_fin_succ,zero]
    simp only [vertex_bot,true_and]
    rw [← List.ofFn_succ (f := fun i : Fin (d+1) => F i.succ)]
    simp only [List.mem_ofFn,forall_exists_index]
    exact ⟨fun h _ i e => e ▸ h i,fun h i => h _ i rfl⟩

/-- The indexed flag is exact iff it passes the boundary tests and each
consecutive block is semistable. -/
theorem indexed_exact_iff (F : Fin (d+1) → Submodule ℝ E)
    (mono : StrictMono F) (zero : F 0 = ⊥) (last : F (Fin.last d) = ⊤)
    (full : ∀ i, Full M (F i)) :
    (∀ U, Vertex M U ↔ ∃ k, F k = U) ↔
      (∀ k, Vertex M (F k)) ∧ ∀ i : Fin d, BlockSemistable M (F i.castSucc) (F i.succ) := by
  cases d with
  | zero =>
    have bot_top : (⊥ : Submodule ℝ E) = ⊤ := zero.symm.trans last
    constructor
    · exact fun h => ⟨fun i => (h _).mpr ⟨i,rfl⟩,fun i => Fin.elim0 i⟩
    · intro h U
      have e : F 0 = U :=
        zero.trans (le_antisymm bot_le (bot_top ▸ le_top : U ≤ ⊥))
      exact iff_of_true (e ▸ h.1 0) ⟨0,e⟩
  | succ d =>
    have c := indexed_cuts F mono last full
    rw [zero] at c
    have mem (U) : (∃ k, F k = U) ↔
        U ∈ ⊥ :: F (0 : Fin (d+1)).succ :: (List.ofFn fun i : Fin d => F i.succ.succ) := by
      rw [← List.mem_ofFn, List.ofFn_succ, List.ofFn_succ, zero]
    simp only [mem]
    rw [← indexed_blocks,zero,show (∀ T, Vertex M T ↔ T ∈ _ ) ↔ _ from exact_flag c]
    rw [indexed_boundary_tests F mono zero last full,← indexed_pass,zero,c.passes]

theorem indexed_semistable (F : Fin (d+1) → Submodule ℝ E)
    (mono : StrictMono F) (zero : F 0 = ⊥) (last : F (Fin.last d) = ⊤)
    (full : ∀ i, Full M (F i)) (canonical : ∀ U, Vertex M U ↔ ∃ k, F k = U)
    (i : Fin d) : BlockSemistable M (F i.castSucc) (F i.succ) :=
  ((indexed_exact_iff F mono zero last full).mp canonical).2 i

/-- Strict increase of block means already follows from the vertex
property. No assumption that the list exhausts all vertices is needed. -/
theorem indexed_strictMono (F : Fin (d+1) → Submodule ℝ E)
    (mono : StrictMono F) (zero : F 0 = ⊥) (last : F (Fin.last d) = ⊤)
    (full : ∀ i, Full M (F i)) (vertices : ∀ i, Vertex M (F i)) :
    StrictMono (fun i : Fin d => slope M (F i.castSucc) (F i.succ)) := by
  have passed := (indexed_boundary_tests F mono zero last full).mp vertices
  have bound (i : Fin d) := mean_bounds (full _) (full _) (mono (Fin.castSucc_lt_succ (i := i)))
  cases d with
  | zero => exact fun {i} => Fin.elim0 i
  | succ d =>
    exact Fin.strictMono_iff_lt_succ.mpr fun i =>
      ((bound i.castSucc).2.trans_lt (passed i.castSucc i.succ rfl)).trans_le (bound i.succ).1

/-- On a semistable block the two extremal slopes coincide with the
slope of its chord. -/
theorem BlockSemistable.endpoints {U V : Submodule ℝ E} (h : BlockSemistable M U V)
    (hu : Full M U) (hv : Full M V) (uv : U < V) :
    firstSlope M U V = slope M U V ∧ lastSlope M U V = slope M U V := by
  obtain ⟨fm,ml⟩ := mean_bounds hu hv uv
  obtain ⟨W,hw,uw,wv,e,_⟩ := firstSlope_attained hv uv
  obtain ⟨T,ht,tv,ut,f,_⟩ := lastSlope_attained hu uv
  have inside := (block_support hu uv.le).mp h
  have l := inside.best T ht ut tv.le
  rw [chord_tie M uv] at l
  exact ⟨le_antisymm fm ((h W hw uw wv).trans e.le),
    le_antisymm (f.ge.trans ((slope_left tv _).mpr l)) ml⟩

/-- A rational flag is exactly the canonical flag iff its projected
blocks are semistable and their means are strictly increasing. -/
theorem indexed_canonical_iff (F : Fin (d+1) → Submodule ℝ E)
    (mono : StrictMono F) (zero : F 0 = ⊥) (last : F (Fin.last d) = ⊤)
    (full : ∀ i, Full M (F i)) :
    (∀ U, Vertex M U ↔ ∃ k, F k = U) ↔
      (∀ i : Fin d, BlockSemistable M (F i.castSucc) (F i.succ)) ∧
      StrictMono (fun i : Fin d => slope M (F i.castSucc) (F i.succ)) := by
  rw [indexed_exact_iff F mono zero last full]
  constructor
  · exact fun h => ⟨h.2,indexed_strictMono F mono zero last full h.1⟩
  rintro ⟨blocks,inc⟩
  refine ⟨(indexed_boundary_tests F mono zero last full).mpr ?_,blocks⟩
  intro i j e
  have eq (k : Fin d) := (blocks k).endpoints (full _) (full _) (mono Fin.castSucc_lt_succ)
  rw [(eq i).2,(eq j).1]
  exact inc (show i < j from Fin.lt_def.mpr (by rw [e]; exact Nat.lt_succ_self _))

open Module Submodule

/-- Existence requires no input flag. A vertex is determined by its rank
because all vertices are comparable, so we enumerate the occurring ranks
in increasing order. -/
theorem exists_indexed_canonical (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ (d : ℕ) (F : Fin (d+1) → Submodule ℝ E),
      StrictMono F ∧ F 0 = ⊥ ∧ F (Fin.last d) = ⊤ ∧ (∀ i, Full M (F i)) ∧
        ∀ U, Vertex M U ↔ ∃ k, F k = U := by
  let ranks := {n : ℕ | ∃ U, Vertex M U ∧ finrank ℝ U = n}
  have fin : ranks.Finite := by
    refine (Set.finite_Iic (finrank ℝ E)).subset ?_
    rintro n ⟨U,_,rfl⟩
    exact U.finrank_le
  have pos : 0 < fin.toFinset.card := Finset.card_pos.mpr
    ⟨_,fin.mem_toFinset.mpr ⟨⊥,vertex_bot,rfl⟩⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let rank := fin.toFinset.orderIsoOfFin hd
  have pick (i : Fin (d+1)) : ∃ U, Vertex M U ∧ finrank ℝ U = (rank i).val :=
    fin.mem_toFinset.mp (rank i).property
  choose F vertex dimF using pick
  have mono : StrictMono F := by
    intro i j ij
    have lt : finrank ℝ (F i) < finrank ℝ (F j) := by
      rw [dimF,dimF]
      exact rank.strictMono ij
    rcases (vertex i).chain (vertex j) with le|ge
    · exact lt_of_le_not_ge le (fun ge => lt.not_ge (finrank_mono ge))
    · exact (lt.not_ge (finrank_mono ge)).elim
  have listed (U) : Vertex M U ↔ ∃ k, F k = U := by
    constructor
    · intro v
      let n : fin.toFinset := ⟨finrank ℝ U,fin.mem_toFinset.mpr ⟨U,v,rfl⟩⟩
      obtain ⟨i,hi⟩ := rank.surjective n
      have e : finrank ℝ (F i) = finrank ℝ U := (dimF i).trans (congrArg Subtype.val hi)
      refine ⟨i,?_⟩
      rcases (vertex i).chain v with le|ge
      · exact eq_of_le_of_finrank_eq le e
      · exact (eq_of_le_of_finrank_eq ge e.symm).symm
    · rintro ⟨i,rfl⟩
      exact vertex i
  obtain ⟨i,hi⟩ := (listed ⊥).mp vertex_bot
  obtain ⟨j,hj⟩ := (listed ⊤).mp vertex_top
  exact ⟨d,F,mono,le_antisymm ((mono.monotone (Fin.zero_le i)).trans hi.le) bot_le,
    le_antisymm le_top (hj.ge.trans (mono.monotone (Fin.le_last j))),
    fun k => (vertex k).choose_spec.choose_spec.2.1.1,listed⟩

end Persistence
