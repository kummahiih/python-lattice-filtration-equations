import Persistence.Four
import Persistence.Duality

/-! CCXXX §5.1. From cost bounds to all the simultaneous adaptation tests. -/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C W H : Submodule ℝ E}
    {x y z w : E}

variable {ι : Type} [Finite ι] {F : ι → Submodule ℝ E}

def Triples (F : ι → Submodule ℝ E) :=
  ∀ i j k, F i ⊓ (F j ⊔ F k) = F i ⊓ F j ⊔ F i ⊓ F k

def FourCost (M : Submodule ℤ E) (F : ι → Submodule ℝ E) :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    cost M (F i) + cost M (F j) + cost M (F k) + cost M (F l) < 4 * cThree

theorem single_tests (h : Normalized M) (full : ∀ i, Full M (F i))
    (size : Nat.card ι ≤ 4) (t : Triples F) (s : FourCost M F)
    (i : ι) (J : Set ι) (hi : i ∉ J) :
    F i ⊓ join F J = join (fun j => F i ⊓ F j) J := by
  have b := (Set.ncard_le_card (insert i J)).trans size
  rw [Set.ncard_insert_of_notMem hi] at b
  have cases : J.ncard = 0 ∨ J.ncard = 1 ∨ J.ncard = 2 ∨ J.ncard = 3 := by omega
  rcases cases with a|a|a|a
  · have := (Set.ncard_eq_zero (s := J)).mp a
    subst J
    simp [join]
  · obtain ⟨j,rfl⟩ := Set.ncard_eq_one.mp a
    simp [join]
  · obtain ⟨j,k,_,rfl⟩ := Set.ncard_eq_two.mp a
    simpa only [join,iSup_insert,iSup_singleton] using t i j k
  · obtain ⟨j,k,l,jk,jl,kl,rfl⟩ := Set.ncard_eq_three.mp a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hi
    simpa only [join,iSup_insert,iSup_singleton,sup_assoc] using
      sharp_four h (full i) (full j) (full k) (full l) (t k i j) (t l j k)
        (t i k l) (t j l i) (s i j k l hi.1 hi.2.1 hi.2.2 jk jl kl)


theorem perp_meet (A B : Submodule ℝ E) : (A ⊓ B)ᗮ = Aᗮ ⊔ Bᗮ := by
  have e := congrArg Submodule.orthogonal (inf_orthogonal Aᗮ Bᗮ)
  simpa only [orthogonal_orthogonal] using e

theorem Triples.perp (t : Triples F) : Triples (fun i => (F i)ᗮ) := by
  intro i j k
  have d : F i ⊔ (F j ⊓ F k) = (F i ⊔ F j) ⊓ (F i ⊔ F k) := by
    rw [inf_comm (F i ⊔ F j),sup_inf_assoc_of_le (F k) (show F i ≤ F i ⊔ F j from le_sup_left),t k i j,
      ← sup_assoc,sup_eq_left.mpr (show F k ⊓ F i ≤ F i from inf_le_right),inf_comm (F k)]
  simpa only [← inf_orthogonal,perp_meet] using congrArg Submodule.orthogonal d

theorem perp_join (F : ι → Submodule ℝ E) (C : Set ι) :
    (join F C)ᗮ = meet (fun i => (F i)ᗮ) C := by
  induction C, Set.toFinite C using Set.Finite.induction_on with
  | empty => simp [join,meet]
  | @insert i J _ _ ih =>
    rw [show join F (insert i J) = F i ⊔ join F J by simp only [join,iSup_insert],
      ← inf_orthogonal,ih,meet_insert,inf_comm]

variable [IsZLattice ℝ M]

theorem dual_tests (h : Normalized M) (full : ∀ i, Full M (F i))
    (size : Nat.card ι ≤ 4) (t : Triples F) (s : FourCost M F)
    (i : ι) (C : Set ι) (hi : i ∉ C) :
    F i ⊔ meet F C = meet (fun j => F i ⊔ F j) C := by
  have sd : FourCost (dual M) (fun j => (F j)ᗮ) := by
    intro a b c d
    simp only [normalized_dual_cost h (full _)]
    exact s a b c d
  have eq := single_tests (normalized_dual h) (fun j => (full j).dual) size t.perp sd i C hi
  simpa only [perp_meet,perp_join,orthogonal_orthogonal] using congrArg Submodule.orthogonal eq


/-- Four spaces with distributive triples also admit a common integral
basis if each cost is below the higher threshold. -/
theorem four_of_triples (h : Normalized M) (full : ∀ i, Full M (F i))
    (size : Nat.card ι ≤ 4) (t : Triples F) (cheap : ∀ i, cost M (F i) < cThree) :
    let A := fun i => inside M (F i)
    Adapted A ∧ ∀ p : ℕ, Adapted (fun i => (A i).baseChange (ZMod p)) := by
  have s : FourCost M F := fun i j k l _ _ _ _ _ _ => by
    linarith only [cheap i,cheap j,cheap k,cheap l]
  exact four_adapted h full (fun i => (cheap i).le)
    (by linarith [constants.1,constants.2.1]) size constants.2.2
    (single_tests h full size t s) (dual_tests h full size t s)

/-- CCXXX Theorem 5.1, including the integral basis and all reductions. -/
theorem four_subspaces (h : Normalized M) (full : ∀ i, Full M (F i))
    (size : Nat.card ι ≤ 4) (cheap : ∀ i, cost M (F i) < cTwo) :
    let A := fun i => inside M (F i)
    Adapted A ∧ Adapted (fun i => (A i).baseChange ℚ) ∧
      ∀ p : ℕ, Adapted (fun i => (A i).baseChange (ZMod p)) := by
  have t : Triples F := fun i j k => sharp_triple h (full i) (full j) (full k)
    (by linarith only [cheap i,cheap j,cheap k])
  obtain ⟨intg,red⟩ := four_of_triples h full size t
    (fun i => by linarith [cheap i,constants.1,constants.2.1])
  refine ⟨intg,?_,red⟩
  obtain ⟨κ,b,S,hb⟩ := intg
  refine ⟨κ,b.baseChange ℚ,S,fun i => ?_⟩
  dsimp only at hb ⊢
  rw [hb,Submodule.baseChange_span,Set.image_image]
  congr 2
  exact funext fun j => (b.baseChange_apply ℚ j).symm


/-- The four-way lower bound is on the total. No individual cutoff
or integrality condition is needed for the real adaptation test. -/
theorem incompatible_total [Fintype ι] (h : Normalized M) (full : ∀ i, Full M (F i))
    (size : Nat.card ι ≤ 4) (t : Triples F) (bad : ¬Adapted F) :
    4 * cThree ≤ ∑ i, cost M (F i) := by
  classical
  by_contra! small
  have s : FourCost M F := by
    intro i j k l ij ik il jk jl kl
    have le : ∑ a ∈ ({i,j,k,l} : Finset ι), cost M (F a) ≤ ∑ a, cost M (F a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => h.nonneg (full a))
    simpa [ij,ik,il,jk,jl,kl,add_assoc] using le.trans_lt small
  exact bad ((field_iff F).mpr (four_identities F size (single_tests h full size t s)
    (dual_tests h full size t s)))

end Persistence.Adaptation
