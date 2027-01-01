import Persistence.GeometricIncidence

/-! CCXXX §6.1. Compare actual strict endpoint tests on modified normalized
grades, with the original slope gaps restored. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}

/-- The chosen vulnerable cuts. A gap between two lines can be arbitrarily
small. There is no condition on an unselected cut. -/
def Qualifies (p : ℕ) (r : Fin d → ℕ) (selected : Fin d → Prop) (g : Fin d → ℝ) :=
  ∀ i j : Fin d, selected i → j.val = i.val + 1 →
    0 < g i ∧ Allowance (max (r i) (r j)) (Real.logb 2 p - g i)

theorem Qualifies.budgets (q : Qualifies p r selected g) :
    ∃ δ : Fin d → ℝ, (∀ i, Allowance (r i) (δ i) ∧ δ i < Real.logb 2 p) ∧
      ∀ i j : Fin d, selected i → j.val = i.val + 1 →
        Real.logb 2 p - g i ≤ δ i ∧ Real.logb 2 p - g i ≤ δ j := by
  classical
  let inc (k i : Fin d) := selected i ∧ ∃ j : Fin d, j.val = i.val + 1 ∧ (k = i ∨ k = j)
  let s (k : Fin d) := insert (0:ℝ) ((Finset.univ.filter (inc k)).image (fun i => Real.logb 2 p - g i))
  have ne (k) : (s k).Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  refine ⟨fun k => (s k).max' (ne k),?_,?_⟩
  · intro k
    dsimp only
    have mem := (s k).max'_mem (ne k)
    rcases Finset.mem_insert.mp mem with e|m
    · rw [e]
      exact ⟨⟨le_rfl,fun _ => by linarith [constants.1]⟩,
        Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_lt)⟩
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp m
    obtain ⟨sel,j,adj,side⟩ := (Finset.mem_filter.mp hi).2
    rw [← e]
    refine ⟨(q i j sel adj).2.smaller ?_,sub_lt_self _ (q i j sel adj).1⟩
    rcases side with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro i j sel adj
    have both (k) (side : k = i ∨ k = j) : Real.logb 2 p - g i ≤ (s k).max' (ne k) := by
      apply Finset.le_max'
      apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,sel,j,adj,side⟩,rfl⟩)
    exact ⟨both i (Or.inl rfl),both j (Or.inr rfl)⟩


variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]

abbrev ranks (E : Fin d → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] := fun i => finrank ℝ (E i)

/-- A cut at two local times in the same history. -/
def separated (M : ∀ i, Submodule ℤ (E i))
    (e : ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i))
    (g : Fin d → ℝ) (F : Flags (Fin p) (ranks E)) (i j : Fin d) (a b : ℕ) :=
  incoming (preimageGrade (residualSpace (e i) (F i) a)) ⊤ <
    g i + outgoing (preimageGrade (residualSpace (e j) (F j) b)) ⊥

def survives (M : ∀ i, Submodule ℤ (E i))
    (e : ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i))
    (g : Fin d → ℝ) (selected : Fin d → Prop) (w : List ℕ) (F : Flags (Fin p) (ranks E)) :=
  ∀ i j a b, Ordering.prefixTest selected w i j a b → a ≤ ranks E i → b ≤ ranks E j →
    separated M e g F i j a b

variable (h : ∀ i, Normalized (M i))
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
    (e : ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i))
include h rank q


/-- A single product bijection works for all cuts, all words and all
local times at once. The two coordinate hits occur in the same output. -/
theorem simultaneous_failures :
    ∃ c : Change (Matrices (Fin p) (ranks E)), ∀ X (i j : Fin d) a b,
      selected i → j.val = i.val + 1 → a ≤ ranks E i → b ≤ ranks E j →
      ¬separated M e g (forget X) i j a b →
        Hit (coordinates (Fin p) (ranks E i)) (AdaptiveFlags.annihilator ((forget (c.run X) i).val a)) ∧
        Hit (coordinates (Fin p) (ranks E j)) ((forget (c.run X) j).val b) := by
  obtain ⟨δ,ok,le⟩ := q.budgets
  choose c hc using fun i => geometric_change (h i) (ok i).1 (e i)
  refine ⟨productChange c,?_⟩
  intro X i j a b sel adj ha hb fail
  obtain ⟨gap,u⟩ := q i j sel adj
  have lt : Real.logb 2 p - g i < Real.logb 2 p := by linarith
  obtain ⟨hi,hj⟩ := failure_hits (Fact.out : p.Prime) (h i) (h j) (rank i) (rank j)
    (residualSpace (e i) (forget X i) a) (residualSpace (e j) (forget X j) b) (g i)
    ((u.smaller (le_max_left _ _)).prime_bound Fact.out lt)
    ((u.smaller (le_max_right _ _)).prime_bound Fact.out lt) fail
  have l := le i j sel adj
  refine ⟨(hc i (X i) a ha).2 ?_,(hc j (X j) b hb).1 ?_⟩
  · exact (hit_dual (e i) (perfectPair (M i) p) _ (forget X i) a).mpr
      (effective_hit (normalized_dual (h i)) l.1 hi)
  · exact (hit (e j) _ (forget X j) b).mpr (effective_hit (h j) l.2 hj)


omit h rank q in
/-- Uniform matrices give equipotent fibers over each complete history.
The count concerns the original chain experiment, including its word. -/
theorem compare_history (P Q : List ℕ → Flags (Fin p) r → Prop)
    (c : Change (Matrices (Fin p) r))
    (cover : ∀ w X, P w (forget (c.run X)) → Q w (forget X)) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=r) (fun w L => P w.reverse (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=r) (fun w L => Q w.reverse (history (prime p) L))) := by
  classical
  apply PrimeFlags.recombine
  intro w _
  have one (i : Fin d) : Exhaustible (Chain p (r i)) :=
    (GL.finite (n:=r i) (Exhaustible.fin p)).image chainOf (all_chains (prime p))
  obtain ⟨u⟩ := ((Exhaustible.fin d).pi one (fun _ => chainOf (GL.identity _ _))).uniform
  refine ⟨_,_,PrimeFlags.count_predicate u.outcomes u.nd u.all _,
    PrimeFlags.count_predicate u.outcomes u.nd u.all _,?_⟩
  let v := uniform_history (prime p) u
  have mats : Exhaustible (Matrices (Fin p) r) :=
    (Exhaustible.fin d).pi (fun i => GL.finite (n := r i) (Exhaustible.fin p))
      (fun _ => GL.identity _ _)
  obtain ⟨t⟩ := mats.uniform
  obtain ⟨m,hm,fibers⟩ := equal_fibers t
  have cmp : count v.outcomes (P w.reverse) ≤ count v.outcomes (Q w.reverse) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← lift_count t.outcomes v forget m fibers,← lift_count t.outcomes v forget m fibers,
      ← invariant c t (fun X => P w.reverse (forget X))]
    exact count_mono _ (cover w.reverse)
  simp only [v,uniform_history,count,List.countP_map] at cmp
  exact cmp

theorem endpoint_comparison :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => cubicPass (Ordering.prefixTest selected w.reverse) (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e g selected w.reverse (history (prime p) L))) := by
  obtain ⟨c,cover⟩ := simultaneous_failures h rank q e
  apply compare_history (fun w => cubicPass (Ordering.prefixTest selected w))
    (survives M e g selected) c
  intro w X safe i j a b test ha hb
  by_contra fail
  exact safe i j a b test ha hb (cover X i j a b test.1 test.2.1 ha hb fail)

end Persistence.FiniteIncidence
