import Persistence.SwapTest

/-! CCXXX §6.1. The equality shapes for the normalized endpoint law. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}
open Cubic
variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]

theorem axis_pair (i j : Fin d) (adj : j.val = i.val + 1) (x : Fin (r i)) (y : Fin (r j)) :
    ∃ X : Matrices (Fin p) r,
      AdaptiveFlags.annihilator (residual (X i) 1) (axis x) ∧ residual (X j) (r j - 1) (axis y) := by
  obtain ⟨L,hl⟩ := axis_annihilator (p := p) x
  obtain ⟨R,hr⟩ := axis_residual (p := p) y
  let X : Matrices (Fin p) r := fun _ => GL.identity _ _
  refine ⟨Function.update (Function.update X i L) j R,?_,?_⟩
  · rw [Function.update_of_ne (by omega : i ≠ j),Function.update_self]
    exact hl
  · rw [Function.update_self]
    exact hr

omit [Fact p.Prime] in
theorem axis_unique {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) {i j : ι} (sub : K ∙ b i ≤ K ∙ b j) : i = j := by
  by_contra ne
  have n := b.linearIndependent.notMem_span_image (show i ∉ ({j} : Set ι) from ne)
  rw [Set.image_singleton] at n
  exact n (sub (mem_span_singleton_self _))

variable (h : ∀ i, Normalized (M i))
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
include h rank q

theorem afford_axes {b : ∀ i, ModBasis (M i) p} (align : coversCuts M g selected b)
    (rev : PrimeFlags.NoMore (event M (fun k => (b k).equivFun) g selected)
      (event (cubes E) (chart (axes E) p) g selected))
    (i j : Fin d) (s : selected i) (adj : j.val = i.val + 1)
    (l : shortLines (dual (M i)) (Real.logb 2 p - g i) ↪ Fin (ranks E i))
    (r : shortLines (M j) (Real.logb 2 p - g i) ↪ Fin (ranks E j))
    (hl : ∀ U, ((inside (dual (M i)) U.val).baseChange (ZMod p)).map
      (perfectPair (M i) p).toLinearMap = ZMod p ∙ (b i).dualBasis (l U))
    (hr : ∀ V, (inside (M j) V.val).baseChange (ZMod p) = ZMod p ∙ (b j) (r V))
    (x : Fin (ranks E i)) (y : Fin (ranks E j)) :
    ∃ U V, l U = x ∧ r V = y ∧ cost (dual (M i)) U.val + cost (M j) V.val ≤ Real.logb 2 p - g i := by
  obtain ⟨X,hx,hy⟩ := axis_pair (p := p) (r := ranks E) i j adj x y
  have bad := (cubic_failure rank q (axes E) (fun k => cube_orthonormal (E k))
    (forget X) i j 1 (ranks E j - 1) s adj).mpr ⟨coordinate_hit _ x hx,coordinate_hit _ y hy⟩
  obtain ⟨U,hu,V,hv,lu,rv,bound⟩ :=
    (swap_failure h rank q (fun k => (b k).equivFun) (forget X) i j s adj).mp
      (swap_reverse h rank q align rev X i j s adj bad)
  refine ⟨⟨U,hu⟩,⟨V,hv⟩,?_,?_,bound⟩
  · apply Eq.symm
    apply axis_unique (b i).dualBasis
    rw [← hl,lu,perfectPair_annihilator]
    exact (dual_axis_iff (b i) (forget X i) 1 x).mpr hx
  · apply Eq.symm
    apply axis_unique (b j)
    rw [← hr,rv]
    exact (primal_axis_iff (b j) (forget X j) _ y).mpr hy


/-- The selected survival count is the cubic one iff at every selected
cut both lists have full size and every left-right pair is affordable. -/
theorem equality_iff (e : Readout M p) :
    (∃ n, PrimeFlags.Count (event M e g selected) n ∧
      PrimeFlags.Count (event (cubes E) (chart (axes E) p) g selected) n) ↔
    Affordable M p g selected := by
  refine ⟨?_,affordable_equal h rank q e⟩
  rintro ⟨n,hn,hc⟩
  obtain ⟨b,align⟩ := aligned_grades h q
  obtain ⟨m,hm,hf⟩ := chart_counts M e (fun k => (b k).equivFun) g selected
  have eq := hm.unique hn
  have rev : PrimeFlags.NoMore (event M (fun k => (b k).equivFun) g selected)
      (event (cubes E) (chart (axes E) p) g selected) := ⟨m,n,hf,hc,eq.le⟩
  intro i j s adj
  obtain ⟨⟨_,l,_,hl⟩,⟨r,_,hr,_⟩⟩ := align i j s adj
  have hit := afford_axes h rank q align rev i j s adj l r hl hr
  have ontoL : Function.Surjective l := by
    intro x
    obtain ⟨U,_,e',_,_⟩ := hit x ⟨0,ranks_pos rank j⟩
    exact ⟨U,e'⟩
  have ontoR : Function.Surjective r := by
    intro y
    obtain ⟨_,V,_,e',_⟩ := hit ⟨0,ranks_pos rank i⟩ y
    exact ⟨V,e'⟩
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofBijective l ⟨l.injective,ontoL⟩),
      Nat.card_fin]
  · rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofBijective r ⟨r.injective,ontoR⟩),
      Nat.card_fin]
  · intro U hu V hv
    obtain ⟨U',V',eu,ev,bound⟩ := hit (l ⟨U,hu⟩) (r ⟨V,hv⟩)
    rw [l.injective eu,r.injective ev] at bound
    exact bound

end Persistence.FiniteIncidence
