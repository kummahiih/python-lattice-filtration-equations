import Persistence.Semistable
import Persistence.Boundary

/-!
CCXXIX §§2 and 7. A candidate flag is exact if the boundary tests
succeed and none of the projected blocks splits. For the entire
modulus interval this becomes a strict gap test at each old vertex
and a non-strict section test in each old grade.
-/
noncomputable section
namespace Persistence
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V W T : Submodule ℝ E}
    {vs : List (Submodule ℝ E)} {m : ℕ}

/-- Apply the given property to every consecutive pair in the flag,
including the last block. -/
def EveryBlock (P : Submodule ℝ E → Submodule ℝ E → Prop)
    (U V : Submodule ℝ E) : List (Submodule ℝ E) → Prop
  | [] => P U V
  | W :: tail => P U V ∧ EveryBlock P V W tail

def ExactFlag (M : Submodule ℤ E) (V : Submodule ℝ E) (vs : List (Submodule ℝ E)) :=
  ∀ T, Vertex M T ↔ T ∈ ⊥ :: V :: vs


theorem Cuts.change (c : Cuts M U V vs) (d : Between M N m) : Cuts N U V vs := by
  induction c with
  | last hu uv => exact .last (d.full.mp hu) uv
  | next hu uv _ ih => exact .next (d.full.mp hu) uv ih

theorem Cuts.rebuilt_lower (c : Cuts M U V vs) (h : Rebuilt M U V vs T) : U ≤ T := by
  induction c with
  | last =>
    rw [Rebuilt] at h
    rcases h with rfl|rfl|⟨lt,_,_⟩
    · exact le_rfl
    · exact le_top
    exact lt.le
  | next _ uv _ ih =>
    rw [Rebuilt] at h
    rcases h with rfl|⟨lt,_,_⟩|r
    · exact le_rfl
    · exact lt.le
    exact uv.le.trans (ih r)

variable [DiscreteTopology M] [IsZLattice ℝ M]

/-- Every extra local vertex supplies an unlisted span, and conversely. -/
theorem Cuts.no_extra (c : Cuts M U V vs) :
    EveryBlock (BlockSemistable M) U V vs ↔
      ∀ T, Rebuilt M U V vs T → T ∈ U :: V :: vs := by
  induction c with
  | @last U hu uv =>
    rw [EveryBlock,block_semistable_iff hu full_top uv]
    simp only [Rebuilt,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ok T (a|b|⟨ut,tv,v⟩)
      · exact Or.inl a
      · exact Or.inr b
      exact False.elim (ok T ut tv v)
    · intro no T ut tv v
      exact (no T (Or.inr (Or.inr ⟨ut,tv,v⟩))).elim ut.ne' tv.ne
  | @next U V W tail hu uv c ih =>
    rw [EveryBlock,block_semistable_iff hu c.pair.1 uv,ih]
    simp only [Rebuilt,List.mem_cons]
    constructor
    · rintro ⟨first,rest⟩ T (a|⟨ut,tv,v⟩|r)
      · exact Or.inl a
      · exact False.elim (first T ut tv v)
      exact Or.inr (rest T r)
    · intro no
      constructor
      · intro T ut tv v
        have mem := (no T (Or.inr (Or.inl ⟨ut,tv,v⟩))).resolve_left ut.ne'
        have listed : T ∈ V :: W :: tail := by simpa only [List.mem_cons] using mem
        exact tv.not_ge (c.rebuilt_lower (c.contains listed))
      · intro T r
        exact (no T (Or.inr (Or.inr r))).resolve_left (uv.trans_le (c.rebuilt_lower r)).ne'

/-- The no-refinement clause of CCXXIX Lemma 2.1. -/
theorem exact_flag (c : Cuts M ⊥ V vs) :
    ExactFlag M V vs ↔ Checks M ⊥ V vs ∧ EveryBlock (BlockSemistable M) ⊥ V vs := by
  rw [c.no_extra]
  constructor
  · intro old
    have chk := (boundary_tests c).mpr (fun X h => (old X).mpr (List.mem_cons_of_mem _ h))
    exact ⟨chk,fun T h => (old T).mp (((reconstruction c).mpr chk T).mp h)⟩
  · rintro ⟨chk,none⟩ T
    rw [← (reconstruction c).mpr chk T]
    exact ⟨none T,c.contains⟩

/-- Grade test in log covolumes. The quotient cost and its section
cost are differences by quotient_cost. Multiplying out the positive
rank denominators keeps the weak inequality at the cutoff. -/
def GradeTest (M : Submodule ℤ E) (m : ℕ) (U V : Submodule ℝ E) :=
  ∀ T, Full M T → U < T → T < V →
    (cost M V - cost M U + Real.logb 2 m * (dim V - dim T)) * (dim T - dim U) ≤
      (cost M T - cost M U) * (dim V - dim U)

theorem uniform_blocks (c : Cuts M U V vs) (hm : 0 < m) :
    (∀ N, Between M N m → EveryBlock (BlockSemistable N) U V vs) ↔
      EveryBlock (GradeTest M m) U V vs := by
  induction c with
  | last hu uv =>
    simp only [EveryBlock]
    exact uniform_block hu full_top uv hm
  | @next U V W tail hu uv c ih =>
    have step := uniform_block hu c.pair.1 uv hm
    simp only [EveryBlock]
    exact ⟨fun h => ⟨step.mp (fun N d => (h N d).1),ih.mp (fun N d => (h N d).2)⟩,
      fun h N d => ⟨step.mpr h.1 N d,ih.mpr h.2 N d⟩⟩

/-- CCXXIX Theorem 7.1, complete old flag clause. Equality concerns
the entire set of canonical spans. Extra vertices are excluded. -/
theorem uniform_flag (c : Cuts M ⊥ V vs) (old : ExactFlag M V vs) (hm : 0 < m) :
    (∀ N, Between M N m → ∀ T, Vertex N T ↔ Vertex M T) ↔
    (∀ T, Vertex M T → ⊥ < T → T < ⊤ →
      Real.logb 2 m < outgoing M T - incoming M T) ∧
      EveryBlock (GradeTest M m) ⊥ V vs := by
  rw [← uniform_blocks c hm]
  constructor
  · intro exactAll
    constructor
    · intro T ht lo hi
      exact (persistence ht lo hi hm).2.1.mp (fun N d => (exactAll N d T).mpr ht)
    · intro N d
      have := discrete_sub d.upper
      have := d.lattice
      exact ((exact_flag (c.change d)).mp (fun T => (exactAll N d T).trans (old T))).2
  · rintro ⟨gaps,blocks⟩ N d
    have := discrete_sub d.upper
    have := d.lattice
    have keep : ∀ X ∈ V :: vs, Vertex N X := by
      intro X hx
      rcases (bot_le : ⊥ ≤ X).eq_or_lt with e|lo
      · rw [← e]; exact vertex_bot
      rcases (le_top : X ≤ ⊤).eq_or_lt with e|hi
      · rw [e]; exact vertex_top
      have h := (old X).mpr (List.mem_cons_of_mem _ hx)
      exact (persistence h lo hi hm).2.1.mpr (gaps X h lo hi) N d
    have same := (exact_flag (c.change d)).mpr
      ⟨(boundary_tests (c.change d)).mpr keep,blocks N d⟩
    exact fun T => (same T).trans (old T).symm

end Persistence
