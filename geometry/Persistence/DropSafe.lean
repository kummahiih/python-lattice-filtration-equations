import Persistence.Affordable

/-!
CCXXX §6.1. On normalized grades all strict gaps above the prime
threshold are automatic at every prefix. Retain equality at the
threshold, since the incoming endpoint can attain it.
-/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives

variable {d p : ℕ} {r : Fin d → ℕ} {g : Fin d → ℝ}

/-- The last grade has no successor and contributes no test. -/
def vulnerable (p : ℕ) (g : Fin d → ℝ) (i : Fin d) : Prop :=
  g i ≤ Real.logb 2 p

/-- The chapter's strict numerical cutoff, imposed only when one of
the two incident ranks exceeds one. -/
def Cutoff (p : ℕ) (r : Fin d → ℕ) (g : Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, vulnerable p g i → j.val = i.val + 1 → 2 ≤ max (r i) (r j) →
    Real.logb 2 p - g i < 6 * cTwo / (5 * (max (r i) (r j) : ℝ) - 4)

theorem qualifies_vulnerable (pos : ∀ i j : Fin d, j.val = i.val + 1 → 0 < g i)
    (cut : Cutoff p r g) : Qualifies p r (vulnerable p g) g := by
  intro i j v adj
  refine ⟨pos i j adj,sub_nonneg.mpr v,?_⟩
  intro big
  have two : (2 : ℝ) ≤ (max (r i) (r j) : ℕ) := by exact_mod_cast big
  rw [Nat.cast_max] at two
  rw [mul_comm,Nat.cast_max]
  exact (lt_div_iff₀ (by linarith)).mp (cut i j v adj big)

variable [Fact p.Prime] {E : Fin d → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]
    (h : ∀ i, Normalized (M i)) (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (e : Readout M p) (g : Fin d → ℝ)
include h rank

/-- The sum of the left dual and right primal first slopes is nonnegative,
so a strictly negative allowance cannot cause failure. -/
theorem separated_safe (F : Flags (Fin p) (ranks E)) (i j : Fin d) (a b : ℕ)
    (safe : Real.logb 2 p < g i) : separated M e g F i j a b := by
  let W := residualSpace (e i) (F i) a
  let Y := residualSpace (e j) (F j) b
  have shift := dual_endpoint (Fact.out : p.Prime) (rank i) W
  have left := first_nonneg (normalized_dual (h i))
    (preimage_between (Fact.out : p.Prime) (Persistence.annihilator W)) (rank i)
  have right := first_nonneg (h j) (preimage_between (Fact.out : p.Prime) Y) (rank j)
  change incoming (preimageGrade W) ⊤ < g i + outgoing (preimageGrade Y) ⊥
  linarith only [shift,left,right,safe]

/-- Joint survival is unchanged by discarding all automatic comparisons,
on the very same word and tuple of flags. -/
theorem survives_vulnerable (w : List ℕ) (F : Flags (Fin p) (ranks E)) :
    survives M e g (fun _ => True) w F ↔ survives M e g (vulnerable p g) w F := by
  constructor
  · intro pass i j a b test ha hb
    exact pass i j a b ⟨trivial,test.2⟩ ha hb
  · intro pass i j a b test ha hb
    rcases le_or_gt (g i) (Real.logb 2 p) with v|safe
    · exact pass i j a b ⟨v,test.2⟩ ha hb
    · exact separated_safe h rank e g F i j a b safe

/-- The subset of complete embedded histories itself is unchanged. -/
theorem event_vulnerable :
    event M e g (fun _ => True) = event M e g (vulnerable p g) := by
  unfold event
  exact congrArg (PrimeFlags.AmbientEvent (prime p) (r := ranks E))
    (funext fun w => funext fun L => propext
      (survives_vulnerable h rank e g w.reverse (history (prime p) L)))

end Persistence.FiniteIncidence
