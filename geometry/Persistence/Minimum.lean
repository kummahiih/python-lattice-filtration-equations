import Persistence.Comparison
import Persistence.CubicEndpoint
import Persistence.CubicModel

/-! CCXXX Theorem 6.1, the coupling and minimum. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}
variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]
variable {C : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (C i)] [∀ i, IsZLattice ℝ (C i)]
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
    (B : ∀ i, Basis (Fin (ranks E i)) ℤ (C i))
    (cube : ∀ i, Orthonormal ℝ (fun j => (B i j : E i)))

abbrev chart (B : ∀ i, Basis (Fin (ranks E i)) ℤ (C i)) (p : ℕ) [Fact p.Prime] :=
  fun i => ((B i).baseChange (ZMod p)).equivFun

include rank q cube

theorem cubic_failure (F : Flags (Fin p) (ranks E)) (i j : Fin d) (a b : ℕ)
    (sel : selected i) (adj : j.val = i.val + 1) :
    ¬separated C (chart B p) g F i j a b ↔
      Hit (coordinates (Fin p) (ranks E i)) (AdaptiveFlags.annihilator ((F i).val a)) ∧
      Hit (coordinates (Fin p) (ranks E j)) ((F j).val b) := by
  obtain ⟨gap,u⟩ := q i j sel adj
  have lt : Real.logb 2 p - g i < Real.logb 2 p := by linarith
  let W := residualSpace (chart B p i) (F i) a
  let Y := residualSpace (chart B p j) (F j) b
  have shift := dual_endpoint (Fact.out : p.Prime) (rank i) W
  change ¬ incoming (preimageGrade W) ⊤ < g i + outgoing (preimageGrade Y) ⊥ ↔ _
  constructor
  · intro fail
    have nonnegA := first_nonneg (normalized_dual (Cubic.normalized (cube i)))
      (preimage_between (Fact.out : p.Prime) (Persistence.annihilator W)) (rank i)
    have nonnegB := first_nonneg (Cubic.normalized (cube j))
      (preimage_between (Fact.out : p.Prime) Y) (rank j)
    refine ⟨(Cubic.dual_hit (B i) (cube i) (rank i) (F i) a u.1 lt
      (u.smaller (le_max_left _ _)).half).mp ?_,
      (Cubic.primal_hit (B j) (cube j) (rank j) (F j) b u.1 lt
        (u.smaller (le_max_right _ _)).half).mp ?_⟩
    · change outgoing (preimageGrade (Persistence.annihilator W)) ⊥ ≤ _
      linarith only [fail,shift,nonnegB]
    · change outgoing (preimageGrade Y) ⊥ ≤ _
      linarith only [fail,shift,nonnegA]
  · rintro ⟨l,r⟩ safe
    have x : outgoing (preimageGrade (Persistence.annihilator W)) ⊥ ≤ 0 :=
      (Cubic.dual_zero (B i) (cube i) (rank i) (F i) a).mpr l
    have y : outgoing (preimageGrade Y) ⊥ ≤ 0 :=
      (Cubic.primal_zero (B j) (cube j) (rank j) (F j) b).mpr r
    linarith only [shift,x,y,safe,u.1]

variable (h : ∀ i, Normalized (M i))
    (e : ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i))
include h

theorem coupling :
    ∃ c : Change (Matrices (Fin p) (ranks E)), ∀ X (i j : Fin d) a b,
      selected i → j.val = i.val + 1 → a ≤ ranks E i → b ≤ ranks E j →
      ¬separated M e g (forget X) i j a b →
      ¬separated C (chart B p) g (forget (c.run X)) i j a b := by
  obtain ⟨c,cover⟩ := simultaneous_failures h rank q e
  exact ⟨c,fun X i j a b sel adj ha hb fail =>
    (cubic_failure rank q B cube _ i j a b sel adj).mpr (cover X i j a b sel adj ha hb fail)⟩


/-- Counts of histories with every selected strict gap intact. These are
counts of subsets of the same ambient embedded-chain experiment. -/
theorem minimum :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives C (chart B p) g selected w.reverse (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e g selected w.reverse (history (prime p) L))) := by
  obtain ⟨c,cover⟩ := coupling rank q B cube h e
  apply compare_history (survives C (chart B p) g selected) (survives M e g selected) c
  intro w X safe i j a b test ha hb
  by_contra fail
  exact cover X i j a b test.1 test.2.1 ha hb fail (safe i j a b test ha hb)


omit cube in
/-- The competing shape is constructed in each grade's Euclidean
space, without an existence or extremizer assumption. -/
theorem cubic_minimum :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives (fun i => Cubic.cube (E i))
          (chart (fun i => Cubic.cubeBasis (E i)) p) g selected w.reverse (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e g selected w.reverse (history (prime p) L))) :=
  minimum rank q (fun i => Cubic.cubeBasis (E i)) (fun i => Cubic.cube_orthonormal (E i)) h e

end Persistence.FiniteIncidence
