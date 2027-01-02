import Persistence.PriceInput
import Persistence.SmithBounds

/-! CCXXIX §4. Label each unit of rank by its actual canonical grade.
A labeling counts each grade with its width. Ordered and geometric
matchings use the same labels but different joint counts. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {d m n : ℕ}

def before (a : Fin d → Fin m) (i : Fin (m+1)) :=
  univ.filter (fun k => (a k).val < i.val)

theorem telescoping {G : Type} [AddCommGroup G] (f : Fin (m+1) → G) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  have a := Fin.sum_univ_succ f
  rw [Fin.sum_univ_castSucc f] at a
  rw [sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (f 0),← a,add_comm])

theorem before_diff (a : Fin d → Fin m) (i : Fin m) :
    (before a i.succ).card = (before a i.castSucc).card +
      (univ.filter fun k => a k = i).card := by
  have eq : before a i.succ =
      before a i.castSucc ∪ (univ.filter fun k => a k = i) := by
    ext x; simp [before]; omega
  rw [eq,card_union_of_disjoint]
  simp [disjoint_left,before]
  intro k h
  omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N]
    {P : Profile M m} {Q : Profile N n} {a : Fin d → Fin m} {b : Fin d → Fin n}

def Labels (P : Profile M m) (a : Fin d → Fin m) :=
  ∀ i, (before a i).card = finrank ℝ (P.F i)

def Geometric (P : Profile M m) (Q : Profile N n) (a : Fin d → Fin m) (b : Fin d → Fin n) :=
  ∀ i j, (before a i ∩ before b j).card = finrank ℝ (P.F i ⊓ Q.F j : Submodule ℝ E)

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem ordered (P : Profile M m) (size : finrank ℝ E = d) :
    ∃ a : Fin d → Fin m, Labels P a ∧ Monotone a := by
  let rank (i : Fin (m+1)) := finrank ℝ (P.F i)
  have last : rank (Fin.last m) = d := by unfold rank; rw [P.last,finrank_top,size]
  have first : rank 0 = 0 := by simp [rank,P.first]
  have mono : StrictMono rank := fun _ _ h => finrank_lt_finrank_of_lt (P.mono h)
  have cut (k : Fin d) : ∃ t : Fin m, ∀ i : Fin (m+1), t.val < i.val ↔ k.val < rank i := by
    let s := univ.filter fun i => k.val < rank i
    have ne : s.Nonempty := ⟨Fin.last m,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    let u := s.min' ne
    have hk : k.val < rank u := (mem_filter.mp (min'_mem s ne)).2
    have nz : u ≠ 0 := by intro e; rw [e,first] at hk; omega
    have pu : 0 < u.val := Nat.pos_of_ne_zero (fun hh => nz (Fin.ext hh))
    refine ⟨⟨u.val-1,by omega⟩,fun i => ?_⟩
    constructor
    · intro lt
      change u.val-1 < i.val at lt
      exact hk.trans_le (mono.monotone (by omega))
    intro hi
    have le : u ≤ i := min'_le _ _ (mem_filter.mpr ⟨mem_univ i,hi⟩)
    change u.val-1 < i.val
    omega
  choose a ha using cut
  refine ⟨a,?_,?_⟩
  · intro i
    have top := mono.monotone (Fin.le_last i)
    suffices (before a i).card = (Finset.range (rank i)).card by simpa only [Finset.card_range] using this
    apply Finset.card_bij (fun k _ => k.val)
    · exact fun k hk => mem_range.mpr ((ha k i).mp (mem_filter.mp hk).2)
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      have e := mem_range.mp hj
      exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,(ha _ _).mpr e⟩,rfl⟩
  intro k l le
  have t := (ha k (a l).succ).mpr
    (lt_of_le_of_lt (show k.val ≤ l.val from le) ((ha l _).mp (by simp)))
  exact Nat.le_of_lt_succ t

theorem Labels.sum (lab : Labels P a) (exact : P.Exact) :
    ∑ i, P.mean (a i) = cost M ⊤ := by
  have multi (j : Fin m) : (univ.filter fun k => a k = j).card = P.width j := by
    have e := before_diff a j
    rw [lab,lab] at e
    have w : P.width j + finrank ℝ (P.F j.castSucc) = finrank ℝ (P.F j.succ) :=
      block_rank (P.step j).le
    omega
  rw [← sum_fiberwise univ a]
  have eq := telescoping (fun i => cost M (P.F i))
  rw [P.last,P.first,cost_bot,sub_zero] at eq
  refine Eq.trans (sum_congr rfl ?_) eq
  intro j _
  rw [(P.grade_face exact j).tie,← width_cast (P.step j).le]
  calc
    _ = ∑ _k ∈ univ.filter (fun k => a k = j), P.mean j :=
      sum_congr rfl (fun k hk => congrArg P.mean (mem_filter.mp hk).2)
    _ = _ := by rw [sum_const,multi,nsmul_eq_mul,mul_comm]; rfl

end Persistence.Smith
