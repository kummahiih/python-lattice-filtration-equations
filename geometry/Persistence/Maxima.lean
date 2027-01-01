import Persistence.Equality

/-! Literal one-maximum-per-side form of CCXXX §6.1. -/
noncomputable section
namespace Persistence.FiniteIncidence
open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open Cubic ShortLines
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {δ θ : ℝ} {p : ℕ} [Fact p.Prime]

theorem longest_line (pos : 0 < finrank ℝ E)
    (n : (shortLines M θ).ncard = finrank ℝ E) :
    ∃ U ∈ shortLines M θ, ∀ V ∈ shortLines M θ, cost M V ≤ cost M U := by
  classical
  have ne : (shortLines M θ).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (n.trans_ne pos.ne')
  let s := (finite_lines M θ).toFinset
  have mem (U) : U ∈ s ↔ U ∈ shortLines M θ := Set.Finite.mem_toFinset _
  obtain ⟨V,hv⟩ := ne
  obtain ⟨U,hu,mx⟩ := s.exists_max_image (cost M) ⟨V,(mem V).mpr hv⟩
  exact ⟨U,(mem U).mp hu,fun W hw => mx W ((mem W).mpr hw)⟩

end Persistence.FiniteIncidence

noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}
open Cubic
variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]

/-- The largest left dual log length plus the largest right primal log
length, tested at each selected cut with its own allowance. -/
def Maxima (M : ∀ i, Submodule ℤ (E i)) (p : ℕ) (g : Fin d → ℝ)
    (selected : Fin d → Prop) :=
  ∀ i j : Fin d, selected i → j.val = i.val + 1 →
    let θ := Real.logb 2 p - g i
    let L := shortLines (dual (M i)) θ
    let R := shortLines (M j) θ
    L.ncard = ranks E i ∧ R.ncard = ranks E j ∧
    ∃ U ∈ L, ∃ V ∈ R,
      (∀ X ∈ L, cost (dual (M i)) X ≤ cost (dual (M i)) U) ∧
      (∀ Y ∈ R, cost (M j) Y ≤ cost (M j) V) ∧
      cost (dual (M i)) U + cost (M j) V ≤ θ


variable (h : ∀ i, Normalized (M i))
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
include h rank q

theorem equality_maxima (e : Readout M p) :
    (∃ n, PrimeFlags.Count (event M e g selected) n ∧
      PrimeFlags.Count (event (cubes E) (chart (axes E) p) g selected) n) ↔
    Maxima M p g selected := by
  rw [equality_iff h rank q e]
  constructor
  · intro yes i j s adj
    obtain ⟨l,r,all⟩ := yes i j s adj
    obtain ⟨U,hu,a⟩ := longest_line (ranks_pos rank i) l
    obtain ⟨V,hv,b⟩ := longest_line (ranks_pos rank j) r
    exact ⟨l,r,U,hu,V,hv,a,b,all U hu V hv⟩
  · intro yes i j s adj
    obtain ⟨l,r,U,_,V,_,a,b,c⟩ := yes i j s adj
    exact ⟨l,r,fun X hx Y hy => (add_le_add (a X hx) (b Y hy)).trans c⟩

end Persistence.FiniteIncidence
