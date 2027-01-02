import Persistence.DeformationBasis
import Persistence.DeformationSections
import Persistence.Witness

/-!
CCXXX §4.1 on embedded lattices. The unique noncoordinate failure at
the wall can be tested using integral differences without computing any
endpoint of the modified lattice. The index cutoff is strict.
-/
noncomputable section
namespace Persistence.Deformation
open Submodule Module Adaptation
open scoped RealInnerProductSpace
variable {k p : ℕ} {t : ℝ}

theorem normalized (hk : 1 < k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Normalized (lattice k t) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ t) := ⟨ht⟩
  refine ⟨by rw [cost,volume_one hk ht,Real.logb_one],?_⟩
  intro U hu
  have rank := U.finrank_le
  rw [finrank_euclideanSpace_fin] at rank
  have h := (scale_bound hk rank ht).trans (section_bound (M := lattice k t) rfl (dot ht) ht ht' hu)
  exact Real.logb_nonneg (by norm_num) (by nlinarith [hu.vol_pos])

theorem plane_cheap (hk : 1 < k) :
    ⊥ < plane k (wall k) ∧
    cost (lattice k (wall k)) (plane k (wall k)) = threshold k * dim (plane k (wall k)) := by
  constructor
  · apply bot_lt_iff_ne_bot.mpr
    intro eq
    have := plane_rank hk (wall_pos hk).le
    rw [eq,finrank_bot] at this
    omega
  rw [plane_cost hk,dim,plane_rank hk (wall_pos hk).le,Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_one,mul_comm]

/-- Every nonzero cheap section contains a basis vector or is the
sum-zero hyperplane. This includes rank two. -/
theorem cheap (hk : 1 < k) {U : Submodule ℝ (Ambient k)}
    (hu : Full (lattice k (wall k)) U) (nz : ⊥ < U)
    (bound : cost (lattice k (wall k)) U ≤ threshold k * dim U) :
    (∃ i, v (wall k) i ∈ U) ∨ U = plane k (wall k) := by
  let : Fact (1 < k) := ⟨hk⟩
  have ht := (wall_pos hk).le
  let : Fact (0 ≤ wall k) := ⟨ht⟩
  refine or_iff_not_imp_left.mpr ?_
  intro no
  push Not at no
  obtain ⟨rank,_,incl⟩ := unique_free (M := lattice k (wall k)) hk (finrank_euclideanSpace_fin) rfl (dot ht) hu nz bound no
  exact eq_of_le_of_finrank_eq (incl _ (fun a => (plane_iff ht a).mpr))
    (rank.trans (plane_rank hk ht).symm)

section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]

theorem vector_bound {x : E} (mem : x ∈ M) (ne : x ≠ 0) :
    outgoing M ⊥ ≤ Real.logb 2 ‖x‖ := by
  have hu := (full_bot (M := M)).adjoin mem
  have lo : (⊥ : Submodule ℝ E) < ⊥ ⊔ ℝ ∙ x :=
    by rw [bot_sup_eq]; exact bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp ne)
  have nx : x ∉ (⊥ : Submodule ℝ E) := ne
  have rank := finrank_sup_span_singleton nx
  have step := step_bound full_bot hu le_sup_left rank
    (x := x) ⟨mem,mem_sup_right (mem_span_singleton_self _)⟩ nx
  obtain ⟨_,_,_,_,best⟩ := outgoing_attained (M := M) (lo.trans_le le_top)
  apply (best _ hu lo).trans
  simpa [slope,dim,rank,proj_apply] using step

end General

theorem endpoint (hk : 1 < k) (hp : p.Prime)
    (cut : (k : ℝ) * threshold k < Real.logb 2 p)
    {N : Submodule ℤ (Ambient k)} (d : Between (lattice k (wall k)) N p) :
    outgoing N ⊥ ≤ threshold k ↔
      (∃ i, v (wall k) i ∈ N) ∨ ∀ i j, v (wall k) i - v (wall k) j ∈ N := by
  let : Fact (1 < k) := ⟨hk⟩
  have ht := (wall_pos hk).le
  let : Fact (0 ≤ wall k) := ⟨ht⟩
  have rank : (⊥ : Submodule ℝ (Ambient k)) < ⊤ := (plane_cheap hk).1.trans_le le_top
  have iff := cheap_witness (normalized hk ht (wall_le_one hk)) d hp rank (threshold_pos hk).le
    (by rwa [finrank_euclideanSpace_fin])
  constructor
  · intro test
    obtain ⟨U,hu,nz,bound,inc⟩ := iff.mp test
    rcases cheap hk hu nz bound with ⟨i,hi⟩|rfl
    · exact Or.inl ⟨i,inc ⟨subset_span (Set.mem_range_self _),hi⟩⟩
    right
    intro i j
    by_cases h : i = j
    · rw [h,sub_self]; exact N.zero_mem
    exact inc (diff_mem ht j ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩)
  rintro (⟨i,hi⟩|all)
  · have := discrete_sub d.upper
    have := d.lattice
    exact (vector_bound hi ((independent hk ht).ne_zero i)).trans_eq (line_log hk i)
  apply iff.mpr
  refine ⟨_,plane_full hk ht,(plane_cheap hk).1,(plane_cheap hk).2.le,?_⟩
  let j : Fin k := ⟨0,by omega⟩
  rw [← sect_plane ht j]
  exact span_le.mpr (Set.range_subset_iff.mpr (fun i => all i.val j))

end Persistence.Deformation
