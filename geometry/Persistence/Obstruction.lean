import Persistence.FourSpace
import Persistence.Rational

/-! CCXXX §5.1. Total cost bounds from failure of rational adaptation. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem triples_of_distinct {ι : Type} {F : ι → Submodule ℝ E}
    (test : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      F i ⊓ (F j ⊔ F k) = F i ⊓ F j ⊔ F i ⊓ F k) : Triples F := by
  intro i j k
  by_cases ij : i = j
  · subst j
    rw [inf_eq_left.mpr le_sup_left, inf_idem, sup_eq_left.mpr inf_le_left]
  by_cases ik : i = k
  · subst k
    rw [inf_eq_left.mpr le_sup_right, inf_idem, sup_eq_right.mpr inf_le_left]
  by_cases jk : j = k
  · subst k
    rw [sup_idem,sup_idem]
  exact test i j k ij ik jk

/-- A rationally incompatible triple in a normalized semistable lattice
costs at least 3c₂. No bound on any individual member is imposed. -/
theorem incompatible_three {F : Fin 3 → Submodule ℝ E} (h : Normalized M)
    (full : ∀ i, Full M (F i))
    (bad : ¬Adapted (fun i => (inside M (F i)).baseChange ℚ)) :
    3 * cTwo ≤ ∑ i, cost M (F i) := by
  by_contra! small
  have t : Triples F := by
    refine triples_of_distinct fun i j k ij ik jk => sharp_triple h (full i) (full j) (full k) ?_
    have le : ∑ a ∈ ({i,j,k} : Finset (Fin 3)), cost M (F a) ≤ ∑ a, cost M (F a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => h.nonneg (full a))
    simpa [ij,ik,jk,add_assoc] using le.trans_lt small
  have s : FourCost M F := by
    intro i j k l ij ik il jk jl kl
    omega
  have size : Nat.card (Fin 3) ≤ 4 := by simp
  apply bad
  exact (rational_adapted full).mp ((field_iff F).mpr
    (four_identities F size (single_tests h full size t s) (dual_tests h full size t s)))

/-- A quadruple incompatible over ℚ whose every three-element
subfamily is adapted over ℚ costs at least 4c₃. An embedding selects
the three distinct indices, with no restriction on coincident spaces. -/
theorem incompatible_four {F : Fin 4 → Submodule ℝ E} (h : Normalized M)
    (full : ∀ i, Full M (F i))
    (three : ∀ f : Fin 3 ↪ Fin 4, Adapted (fun i => (inside M (F (f i))).baseChange ℚ))
    (bad : ¬Adapted (fun i => (inside M (F i)).baseChange ℚ)) :
    4 * cThree ≤ ∑ i, cost M (F i) := by
  refine incompatible_total h full (by simp) ?_ (fun ok => bad ((rational_adapted full).mp ok))
  refine triples_of_distinct fun i j k ij ik jk => ?_
  let f : Fin 3 ↪ Fin 4 :=
    ⟨![i,j,k], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]⟩
  let G := fun a => F (f a)
  have ok : Adapted G := (rational_adapted (fun a => full (f a))).mpr (three f)
  have d := (identities G ok {0} {1,2}).1
  simp only [meet,join,iInf_singleton,iSup_insert,iSup_singleton] at d
  exact d

end Persistence.Adaptation
