import Persistence.AmbientMinimum
import Persistence.MeanBounds

/-! CCXXX §10, lower probability bound on one joint flag experiment.
Use the coordinate test only on the certified subset. On all remaining
vulnerable cuts the two safe endpoint cases need no index cutoff. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {sel risk : Fin d → Prop} {g : Fin d → ℝ}

private theorem first_last {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Submodule ℤ V} [DiscreteTopology S] [IsZLattice ℝ S] (h : Normalized S)
    (rank : (⊥ : Submodule ℝ V) < ⊤)
    {W : Submodule (ZMod p) (ZMod p ⊗[ℤ] S)} (zero : W = ⊥) :
    Real.logb 2 p ≤ outgoing (preimageGrade W) ⊥ := by
  have hp := (Fact.out : p.Prime)
  have bd := preimage_between hp W
  have eq : preimageGrade W = dilate p S := by
    ext x
    constructor
    · intro hx
      let z : S := ⟨x,bd.upper hx⟩
      have hw := (preimage_mem hp W z).mp hx
      rw [zero,mem_bot,reduce_zero_iff] at hw
      obtain ⟨y,e⟩ := hw
      refine mem_dilate.mpr ⟨y,y.2,?_⟩
      simpa only [Submodule.coe_smul_of_tower,Nat.cast_smul_eq_nsmul]
        using congrArg (fun u : S => u.val) e.symm
    rintro ⟨y,hy,rfl⟩
    change (p:ℝ) • y ∈ _
    rw [Nat.cast_smul_eq_nsmul]
    exact bd.lower y hy
  have pos : 0 < finrank ℝ V := by
    simpa only [finrank_bot,finrank_top] using finrank_lt_finrank_of_lt rank
  have same : Between S S 1 := ⟨by decide,fun x hx => by simpa,le_rfl⟩
  rw [eq,outgoing_dilate S (Nat.cast_pos.mpr hp.pos) pos]
  exact le_add_of_nonneg_left (first_nonneg h same rank)

/-- Pure flag predicate, independent of geometry. The word here is
already in deletion order. -/
def mixed (risk sel : Fin d → Prop) (w : List ℕ) (F : Flags (Fin p) r) :=
  ∀ i j a b, Ordering.prefixTest risk w i j a b → a ≤ r i → b ≤ r j →
    (sel i → ¬ (Hit (coordinates (Fin p) (r i)) (AdaptiveFlags.annihilator ((F i).val a)) ∧
                  Hit (coordinates (Fin p) (r j)) ((F j).val b))) ∧
    (¬ sel i → a = 0 ∨ b = r j)

variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]
    (h : ∀ i, Normalized (M i)) (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (e : Readout M p)

include h rank in
theorem ends (F : Flags (Fin p) (ranks E)) (i j : Fin d) (a b : ℕ)
    (pos : 0 < g i) (endpt : a = 0 ∨ b = ranks E j) :
    separated M e g F i j a b := by
  let W := residualSpace (e i) (F i) a
  let Y := residualSpace (e j) (F j) b
  have shift := dual_endpoint (Fact.out : p.Prime) (rank i) W
  change incoming (preimageGrade W) ⊤ < g i + outgoing (preimageGrade Y) ⊥
  rcases endpt with rfl|rfl
  · have l := first_last (normalized_dual (h i)) (rank i)
      (W:=Persistence.annihilator W) (dual_zero (e i) (perfectPair (M i) p) (F i))
    have r := first_nonneg (h j) (preimage_between (Fact.out : p.Prime) Y) (rank j)
    linarith only [shift,l,r,pos]
  · have l := first_nonneg (normalized_dual (h i))
      (preimage_between (Fact.out : p.Prime) (Persistence.annihilator W)) (rank i)
    have r := first_last (h j) (rank j) (W:=Y) (residual_last (e j) (F j))
    linarith only [shift,l,r,pos]

/-- No independence between the two hits of one grade is required. -/
def mixedEvent (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) (risk sel : Fin d → Prop) :=
  PrimeFlags.AmbientEvent (prime p) (r:=r)
    (fun w L => mixed risk sel w.reverse (history (prime p) L))

include h rank in
theorem mixed_lower (q : Qualifies p (ranks E) sel g)
    (pos : ∀ i j : Fin d, j.val = i.val + 1 → 0 < g i) (risk : Fin d → Prop) :
    PrimeFlags.NoMore (mixedEvent p (ranks E) risk sel) (event M e g risk) := by
  obtain ⟨c,cover⟩ := simultaneous_failures h rank q e
  apply compare_history (mixed risk sel) (survives M e g risk) c
  intro w X pass i j a b test ha hb
  obtain ⟨on,off⟩ := pass i j a b test ha hb
  by_cases s : sel i
  · by_contra fail
    exact on s (cover X i j a b s test.2.1 ha hb fail)
  exact ends h rank e (forget X) i j a b (pos i j test.2.1) (off s)

include rank in
theorem mixed_cubic (q : Qualifies p (ranks E) sel g)
    (all : ∀ i j : Fin d, risk i → j.val = i.val + 1 → sel i) :
    mixedEvent p (ranks E) risk sel =
      event (cubes E) (chart (axes E) p) g risk := by
  unfold mixedEvent event
  apply congrArg (PrimeFlags.AmbientEvent (prime p) (r:=ranks E))
  funext w L
  apply propext
  have cmp := cubic_failure rank q (axes E) (fun i => Cubic.cube_orthonormal (E i))
    (history (prime p) L)
  constructor
  · intro pass i j a b test ha hb
    have s := all i j test.1 test.2.1
    by_contra fail
    exact (pass i j a b test ha hb).1 s ((cmp i j a b s test.2.1).mp fail)
  intro pass i j a b test ha hb
  exact ⟨fun s hit => (cmp i j a b s test.2.1).mpr hit (pass i j a b test ha hb),
    fun ns => False.elim (ns (all i j test.1 test.2.1))⟩

end Persistence.FiniteIncidence
