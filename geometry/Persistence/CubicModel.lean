import Persistence.Cubic
import Persistence.PartialSums

/-! A cubic lattice in each Euclidean ambient space. At the comparison
cutoff its full primal and dual short-line lists are the same axes. -/
noncomputable section
namespace Persistence.Cubic
open Module Submodule Adaptation

section Model
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The integer span of a chosen real orthonormal basis. -/
def cube : Submodule ℤ E := span ℤ (Set.range (stdOrthonormalBasis ℝ E).toBasis)

instance cube_discrete : DiscreteTopology (cube E) := by
  unfold cube
  infer_instance

instance cube_lattice : IsZLattice ℝ (cube E) := by
  unfold cube
  infer_instance

def cubeBasis : Basis (Fin (finrank ℝ E)) ℤ (cube E) :=
  (stdOrthonormalBasis ℝ E).toBasis.restrictScalars ℤ

theorem cubeBasis_apply (i : Fin (finrank ℝ E)) :
    (cubeBasis E i : E) = stdOrthonormalBasis ℝ E i := by
  exact ((stdOrthonormalBasis ℝ E).toBasis.restrictScalars_apply ℤ i).trans
    (congrFun (stdOrthonormalBasis ℝ E).coe_toBasis i)

theorem cube_orthonormal : Orthonormal ℝ (fun i => (cubeBasis E i : E)) := by
  rw [funext (cubeBasis_apply E)]
  exact (stdOrthonormalBasis ℝ E).orthonormal

theorem cube_self_dual : dual (cube E) = cube E := dual_eq (cube_orthonormal E)

theorem cube_normalized [MeasurableSpace E] [BorelSpace E] : Normalized (cube E) :=
  normalized (cube_orthonormal E)

end Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {θ : ℝ} {U : Submodule ℝ E}

/-- Count spans, so the two signs of a primitive generator count once. -/
def shortLines (M : Submodule ℤ E) (θ : ℝ) : Set (Submodule ℝ E) :=
  {U | Full M U ∧ finrank ℝ U = 1 ∧ cost M U ≤ θ}

variable {b : Basis (Fin (finrank ℝ E)) ℤ M} (h : Orthonormal ℝ (fun i => (b i : E)))
include h

omit [MeasurableSpace E] [BorelSpace E] in
theorem distinct_axes : Function.Injective (fun i => ℝ ∙ (b i : E)) := by
  intro i j eq
  change ℝ ∙ (b i : E) = ℝ ∙ (b j : E) at eq
  have mem : b i ∈ inside M (ℝ ∙ (b j : E)) := by
    change (b i : E) ∈ ℝ ∙ (b j : E)
    rw [← eq]
    exact mem_span_singleton_self _
  rw [line_inside h,← Set.image_singleton (f := b),b.self_mem_span_image] at mem
  exact mem

theorem axes_eq (pos : 0 ≤ θ) (small : 2 ≤ finrank ℝ E → θ < 1 / 2) :
    shortLines M θ = Set.range (fun i => ℝ ∙ (b i : E)) := by
  ext U
  constructor
  · rintro ⟨hu,dim,cheap⟩
    have nz : ⊥ < U := bot_lt_iff_ne_bot.mpr (fun e => Nat.one_ne_zero (dim.symm.trans (Submodule.finrank_eq_zero.mpr e)))
    have cut : cost M U < 1/2 := by
      by_cases r : 2 ≤ finrank ℝ E
      · exact cheap.trans_lt (small r)
      have top := eq_top_of_finrank_eq (dim.trans
        (show 1 = finrank ℝ E by have := U.finrank_le; omega))
      rw [top,(normalized h).unit]
      norm_num
    obtain ⟨i,hi⟩ := contains h hu cut nz
    exact ⟨i,eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hi)
      ((finrank_span_singleton (h.ne_zero i)).trans dim.symm)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(line h i).1, finrank_span_singleton (h.ne_zero i), (line h i).2.le.trans pos⟩

/-- At each allowed cutoff both lists are the same complete family
of axes. Each line in either list has cost zero. -/
theorem full_lists (pos : 0 ≤ θ) (small : 2 ≤ finrank ℝ E → θ < 1 / 2) :
    shortLines M θ = Set.range (fun i => ℝ ∙ (b i : E)) ∧
    shortLines (dual M) θ = shortLines M θ ∧ (shortLines M θ).Finite ∧
    (shortLines M θ).ncard = finrank ℝ E ∧
    ∀ U ∈ shortLines M θ, cost M U = 0 ∧ cost (dual M) U = 0 := by
  rw [dual_eq h,axes_eq h pos small]
  refine ⟨rfl,rfl,Set.finite_range _,?_,?_⟩
  · rw [Set.ncard_range_of_injective (distinct_axes h),Nat.card_fin]
  · rintro _ ⟨i,rfl⟩
    exact ⟨(line h i).2,(line h i).2⟩

/-- At the slope cutoff these lines are also the entire family of
minimal nonzero witnesses. No higher rank witness is needed. -/
theorem minimal_iff_line (pos : 0 ≤ θ)
    (small : 2 ≤ finrank ℝ E → finrank ℝ E * θ < 1 / 2) :
    Adaptation.Minimal M θ U ↔ U ∈ shortLines M θ := by
  constructor
  · intro hu
    have rk : finrank ℝ U = 1 := by
      have lo := finrank_lt_finrank_of_lt hu.2.1
      rw [finrank_bot] at lo
      by_contra ne
      have le := U.finrank_le
      have d : dim U ≤ finrank ℝ E := by unfold dim; exact_mod_cast le
      have cut : cost M U < 1/2 := by
        have k := hu.2.2.1
        rw [mul_comm] at k
        exact (k.trans (mul_le_mul_of_nonneg_right d pos)).trans_lt (small (by omega))
      obtain ⟨i,hi⟩ := contains h hu.1 cut hu.2.1
      have lt : ℝ ∙ (b i : E) < U := lt_of_le_of_ne ((span_singleton_le_iff_mem _ _).mpr hi)
        (fun e => ne (by rw [← e]; exact finrank_span_singleton (h.ne_zero i)))
      have a := hu.2.2.2 _ (line h i).1
        (bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp (h.ne_zero i))) lt
      rw [(line h i).2] at a
      exact a.not_ge (mul_nonneg pos (by unfold dim; positivity))
    exact ⟨hu.1,rk,by simpa [dim,rk] using hu.2.2.1⟩
  · rintro ⟨hu,rk,cheap⟩
    refine ⟨hu,bot_lt_iff_ne_bot.mpr (fun e => Nat.one_ne_zero (rk.symm.trans (Submodule.finrank_eq_zero.mpr e))),
      by simpa [dim,rk] using cheap,?_⟩
    intro I _ nz lt
    have a := finrank_lt_finrank_of_lt nz
    have z := finrank_lt_finrank_of_lt lt
    rw [finrank_bot] at a
    omega

end Persistence.Cubic
