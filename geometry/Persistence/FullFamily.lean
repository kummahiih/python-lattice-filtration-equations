import Persistence.SharpTriple
import Persistence.Duality

/-!
CCXXX Corollary 5.2. Trim intersections and sums by dimension before
using the sharp triple bound. The index estimate uses the actual two
summands in the integral lifting step.
-/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {τ δ : ℝ}

/-- Taking the positive part also handles the empty family when τ < 0. -/
theorem sharp_family_bound (h : Normalized M)
    (cut : (2 * finrank ℝ E + 1) * τ < 3 * cTwo) : FamilyBound M (max τ 0) := by
  obtain ⟨p,q,r⟩ := constants
  have pos := le_max_right τ 0
  have cap : (2 * finrank ℝ E + 1) * max τ 0 < 3 * cTwo := by
    rcases le_total τ 0 with e | e
    · rw [max_eq_right e,mul_zero]
      exact mul_pos (by norm_num) p
    rwa [max_eq_left e]
  exact ⟨pos,by linarith only [pos,cap,p,q,r],
    fun ha hb hc b => sharp_triple h ha hb hc (b.trans_lt cap)⟩

variable [IsZLattice ℝ M]

/-- A single integral basis simultaneously adapts every section below
the stated cutoff, including its real span. -/
theorem full_family (h : Normalized M) (cut : (2 * finrank ℝ E + 1) * τ < 3 * cTwo) :
    ∃ (ι : Type) (b : Basis ι ℤ M), ∀ U, Full M U → cost M U ≤ τ →
      ∃ S : Set ι, inside M U = span ℤ (b '' S) ∧ U = span ℝ (b.ofZLatticeBasis ℝ M '' S) := by
  obtain ⟨ι,b,f⟩ := (sharp_family_bound h cut).simultaneous h
  exact ⟨ι,b,fun U hu a => f U hu (a.trans (le_max_left _ _))⟩

/-- The basis and its actual dual work throughout both cost families. -/
theorem full_family_dual (h : Normalized M) (cut : (2 * finrank ℝ E + 1) * τ < 3 * cTwo) :
    ∃ (ι : Type) (b : Basis ι ℤ M) (c : Basis ι ℤ (dual M)),
      (∀ (x : dual M) i, c.repr x i = integralPair M x (b i)) ∧
      (∀ U, Full M U → cost M U ≤ τ → ∃ S : Set ι, inside M U = span ℤ (b '' S)) ∧
      (∀ V, Full (dual M) V → cost (dual M) V ≤ τ →
        ∃ S : Set ι, inside (dual M) V = span ℤ (c '' S)) := by
  obtain ⟨ι,b,c,pair,f,g⟩ := (sharp_family_bound h cut).simultaneous_dual h
  exact ⟨ι,b,c,pair,fun U hu a => f U hu (a.trans (le_max_left _ _)),
    fun V hv a => g V hv (a.trans (le_max_left _ _))⟩

/-- At the slope cutoff, use the same basis on primal sections and
the real annihilators of dual sections. The index sets for a dual
section and its annihilator are complements. -/
theorem cheap_families (h : Normalized M) (pos : 0 ≤ δ)
    (cut : (2 * finrank ℝ E + 1) * ((finrank ℝ E - 1) * δ) < 3 * cTwo) :
    ∃ (ι : Type) (b : Basis ι ℤ M) (c : Basis ι ℤ (dual M)),
      (∀ (x : dual M) i, c.repr x i = integralPair M x (b i)) ∧
      (∀ U, Full M U → U < ⊤ → cost M U ≤ δ * dim U →
        ∃ S : Set ι, inside M U = span ℤ (b '' S)) ∧
      (∀ V, Full (dual M) V → V < ⊤ → cost (dual M) V ≤ δ * dim V →
        ∃ S : Set ι, inside M Vᗮ = span ℤ (b '' S) ∧
          inside (dual M) V = span ℤ (c '' Sᶜ)) := by
  have bound (U : Submodule ℝ E) (lt : U < ⊤) : δ * dim U ≤ (finrank ℝ E - 1) * δ := by
    have d := finrank_lt_finrank_of_lt lt
    rw [finrank_top] at d
    rw [mul_comm δ]
    apply mul_le_mul_of_nonneg_right _ pos
    rw [le_sub_iff_add_le,dim]
    exact_mod_cast Nat.succ_le_of_lt d
  obtain ⟨ι,b,f⟩ := full_family h cut
  have : Finite ι := Module.Finite.finite_basis b
  obtain ⟨c,pair⟩ := dual_basis b
  refine ⟨ι,b,c,pair,?_,?_⟩
  · intro U hu lt a
    obtain ⟨S,hs,_⟩ := f U hu (a.trans (bound U lt))
    exact ⟨S,hs⟩
  intro V hv lt a
  have hu : Full M Vᗮ := by simpa only [dual_dual] using hv.dual
  have e := normalized_dual_cost h hu
  rw [orthogonal_orthogonal] at e
  obtain ⟨S,hs,coord⟩ := f Vᗮ hu (e.ge.trans (a.trans (bound V lt)))
  exact ⟨S,hs,by simpa only [orthogonal_orthogonal] using dual_coordinates b c pair coord⟩

end Persistence.Adaptation
