import Persistence.Affordable
import Persistence.BoundaryFlags
import Persistence.LineFailure
import Persistence.StrictCount
import Persistence.SwapWord

/-! A single adjacent swap isolates a pair of line tests. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}
open Cubic
variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]
variable (h : ∀ i, Normalized (M i))
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
include h rank q

omit h q [∀ i, BorelSpace (E i)] [∀ i, MeasurableSpace (E i)] in
theorem ranks_pos (i) : 0 < ranks E i := by
  simpa only [finrank_bot,finrank_top] using finrank_lt_finrank_of_lt (rank i)

theorem safe_end (e : Readout M p) (F : Flags (Fin p) (ranks E))
    (i j : Fin d) (a t : ℕ) (s : selected i) (adj : j.val = i.val + 1)
    (endpt : a = 0 ∨ t = ranks E j) : separated M e g F i j a t := by
  obtain ⟨gap,u⟩ := q i j s adj
  have lt := sub_lt_self (Real.logb 2 p) gap
  apply safe_zero (Fact.out : p.Prime) (h i) (h j) (rank i) (rank j)
    (residualSpace (e i) (F i) a) (residualSpace (e j) (F j) t) (g i)
    ((u.smaller (le_max_left _ _)).prime_bound Fact.out lt)
    ((u.smaller (le_max_right _ _)).prime_bound Fact.out lt)
  rcases endpt with rfl|rfl
  · exact Or.inl (FiniteIncidence.dual_zero (e i) (perfectPair (M i) p) (F i))
  · exact Or.inr (residual_last (e j) (F j))

theorem isolated (e : Readout M p) (F : Flags (Fin p) (ranks E))
    (i j : Fin d) {w : List ℕ}
    (test : Ordering.prefixTest selected w i j 1 (ranks E j - 1))
    (onlyRisk : ∀ k l a t, Ordering.prefixTest selected w k l a t →
      a = 0 ∨ t = ranks E l ∨ (k = i ∧ l = j ∧ a = 1 ∧ t = ranks E j - 1)) :
    survives M e g selected w F ↔ separated M e g F i j 1 (ranks E j - 1) := by
  constructor
  · exact fun safe => safe i j _ _ test (ranks_pos rank i) (Nat.sub_le _ _)
  intro safe k l a t pr _ _
  rcases onlyRisk k l a t pr with z|z|⟨rfl,rfl,rfl,rfl⟩
  · exact safe_end h rank q e F _ _ _ _ pr.1 pr.2.1 (Or.inl z)
  · exact safe_end h rank q e F _ _ _ _ pr.1 pr.2.1 (Or.inr z)
  · exact safe


theorem swap_failure (e : Readout M p) (F : Flags (Fin p) (ranks E))
    (i j : Fin d) (s : selected i) (adj : j.val = i.val + 1) :
    ¬separated M e g F i j 1 (ranks E j - 1) ↔
      ∃ U ∈ shortLines (dual (M i)) (Real.logb 2 p - g i),
      ∃ V ∈ shortLines (M j) (Real.logb 2 p - g i),
        (inside (dual (M i)) U).baseChange (ZMod p) =
          Persistence.annihilator (residualSpace (e i) (F i) 1) ∧
        (inside (M j) V).baseChange (ZMod p) = residualSpace (e j) (F j) (ranks E j - 1) ∧
        cost (dual (M i)) U + cost (M j) V ≤ Real.logb 2 p - g i := by
  obtain ⟨gap,u⟩ := q i j s adj
  have lt := sub_lt_self (Real.logb 2 p) gap
  exact line_failure (Fact.out : p.Prime) (h i) (h j) (rank i) (rank j)
    (residualSpace (e i) (F i) 1) (residualSpace (e j) (F j) (ranks E j - 1)) (g i)
    ((u.smaller (le_max_left _ _)).prime_bound Fact.out lt)
    ((u.smaller (le_max_right _ _)).prime_bound Fact.out lt)
    (dual_one (e i) (perfectPair (M i) p) (F i) (ranks_pos rank i))
    (residual_one (e j) (F j) (ranks_pos rank j))

theorem swap_cover {b : ∀ i, ModBasis (M i) p} (align : coversCuts M g selected b)
    (F : Flags (Fin p) (ranks E)) (i j : Fin d) (s : selected i) (adj : j.val = i.val + 1)
    (fail : ¬separated M (fun k => (b k).equivFun) g F i j 1 (ranks E j - 1)) :
    ¬separated (cubes E) (chart (axes E) p) g F i j 1 (ranks E j - 1) := by
  obtain ⟨U,hu,V,hv,lu,rv,_⟩ :=
    (swap_failure h rank q (fun k => (b k).equivFun) F i j s adj).mp fail
  obtain ⟨⟨_,l,_,hl⟩,⟨r,_,hr,_⟩⟩ := align i j s adj
  apply (cubic_failure rank q (axes E) (fun k => cube_orthonormal (E k)) F i j _ _ s adj).mpr
  constructor
  · apply coordinate_hit _ (l ⟨U,hu⟩)
    apply (dual_axis_iff (b i) (F i) 1 _).mp
    rw [← hl,lu,perfectPair_annihilator]
  · apply coordinate_hit _ (r ⟨V,hv⟩)
    apply (primal_axis_iff (b j) (F j) _ _).mp
    rw [← hr,rv]


/-- Equality in the ambient count forces pointwise agreement on a
single-swap schedule in the fixed line coordinates. This step uses
the adaptive comparison on all the other words. -/
theorem swap_reverse {b : ∀ i, ModBasis (M i) p} (align : coversCuts M g selected b)
    (rev : PrimeFlags.NoMore (event M (fun k => (b k).equivFun) g selected)
      (event (cubes E) (chart (axes E) p) g selected))
    (X : Matrices (Fin p) (ranks E)) (i j : Fin d) (s : selected i) (adj : j.val = i.val + 1)
    (fail : ¬separated (cubes E) (chart (axes E) p) g (forget X) i j 1 (ranks E j - 1)) :
    ¬separated M (fun k => (b k).equivFun) g (forget X) i j 1 (ranks E j - 1) := by
  let e : Readout M p := fun k => (b k).equivFun
  let f := chart (axes E) p
  let P := survives (cubes E) f g selected
  let Q := survives M e g selected
  obtain ⟨w,hw,test,risk⟩ := swap_word (ranks E) (ranks_pos rank) i j adj s
  obtain ⟨c,hc⟩ := coupling rank q (axes E) (fun k => cube_orthonormal (E k)) h e
  have cover (v Y) : P v (forget (c.run Y)) → Q v (forget Y) := by
    intro yes k l a t pr ha ht
    by_contra no
    exact hc Y k l a t pr.1 pr.2.1 ha ht no (yes k l a t pr ha ht)
  have shut (Y) := isolated (fun k => cube_normalized (E k)) rank q f (forget Y) i j test risk
  have safe (Y) := isolated h rank q e (forget Y) i j test risk
  have same (Y) : P w.reverse (forget Y) → Q w.reverse (forget Y) := by
    intro yes
    refine (safe Y).mpr ?_
    by_contra no
    exact swap_cover h rank q align (forget Y) i j s adj no ((shut Y).mp yes)
  intro yes
  exact fail ((shut X).mp (compare_history_eq_at P Q c cover rev w hw same X ((safe X).mpr yes)))

end Persistence.FiniteIncidence
