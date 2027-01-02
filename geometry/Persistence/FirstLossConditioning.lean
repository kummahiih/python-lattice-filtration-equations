import Persistence.FirstLossPrefixes

/-!
CCXXX §8. Hold a deletion word and all flags except one fixed. Split
survival into the comparisons away from that grade and its two lists
of incident tests. Each new shape and flag uses exactly the same lists.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Cubic FiniteIncidence LatticeFiltration AdaptiveFlags
open FlagRepresentatives

/-- A normalized Euclidean grade with residue coordinates. Bundling
the basis with its lattice allows either one to change at a single slot. -/
structure Grade (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : ℕ) [Fact p.Prime] where
  M : Submodule ℤ E
  discrete : DiscreteTopology M
  lattice : IsZLattice ℝ M
  normal : Normalized M
  b : ModBasis M p

attribute [local instance] Grade.discrete Grade.lattice

variable {p n : ℕ} [Fact p.Prime] {δ : ℝ}

section Prices
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Grade.primal (Q : Grade E p) (L : Flag (Fin p) (finrank ℝ E)) (t : ℕ) :=
  outgoing (preimageGrade (residualSpace Q.b.equivFun L t)) ⊥

def Grade.opposite (Q : Grade E p) (L : Flag (Fin p) (finrank ℝ E)) (t : ℕ) :=
  outgoing (preimageGrade (Persistence.annihilator (residualSpace Q.b.equivFun L t))) ⊥

end Prices

variable {d : ℕ} {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (Q : ∀ i, Grade (E i) p) (F : Flags (Fin p) (ranks E)) (u : Fin d)
    (w : List ℕ) (g : Fin d → ℝ) (sel : Fin d → Prop)
    (cap : ∀ i j : Fin d, sel i → j.val = i.val + 1 → Real.logb 2 p - g i ≤ δ)

/-- The chosen grade is on the right of this cut. -/
def primalTests : PrefixTests (ranks E u) δ where
  test t c θ := ∃ i a, Ordering.prefixTest sel w i u a t ∧ a ≤ ranks E i ∧ t ≤ ranks E u ∧
    c = (Q i).opposite (F i) a ∧ θ = Real.logb 2 p - g i
  bound := by
    rintro t _ _ ⟨i,a,test,_,ht,rfl,rfl⟩
    exact ⟨ht,first_nonneg (normalized_dual (Q i).normal) (preimage_between Fact.out _) (rank i),
      cap i u test.1 test.2.1⟩

/-- The chosen grade is on the left of this cut. -/
def dualTests : PrefixTests (ranks E u) δ where
  test t c θ := ∃ j a, Ordering.prefixTest sel w u j t a ∧ t ≤ ranks E u ∧ a ≤ ranks E j ∧
    c = (Q j).primal (F j) a ∧ θ = Real.logb 2 p - g u
  bound := by
    rintro t _ _ ⟨j,a,test,ht,_,rfl,rfl⟩
    exact ⟨ht,first_nonneg (Q j).normal (preimage_between Fact.out _) (rank j),
      cap u j test.1 test.2.1⟩

def outside :=
  ∀ i j a b, i ≠ u → j ≠ u → Ordering.prefixTest sel w i j a b →
    a ≤ ranks E i → b ≤ ranks E j →
    Real.logb 2 p - g i < (Q i).opposite (F i) a + (Q j).primal (F j) b

/-- Change just the designated grade and its flag in the original
endpoint test at every prefix. -/
def trial (S : Grade (E u) p) (L : Flag (Fin p) (ranks E u)) :=
  let R := Function.update Q u S
  survives (fun i => (R i).M) (fun i => (R i).b.equivFun) g sel w (Function.update F u L)

include rank in
private theorem prices_iff :
    survives (fun i => (Q i).M) (fun i => (Q i).b.equivFun) g sel w F ↔
    ∀ i j a b, Ordering.prefixTest sel w i j a b → a ≤ ranks E i → b ≤ ranks E j →
      Real.logb 2 p - g i < (Q i).opposite (F i) a + (Q j).primal (F j) b := by
  unfold survives
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  unfold separated Grade.opposite Grade.primal
  rw [dual_endpoint Fact.out (rank i)]
  constructor <;> intro ok <;> linarith

/-- The outside event and both incident lists can be fixed before
quantifying over the new lattice and flag. This also handles a grade at
either end, an empty selection and prefixes repeating a local count. -/
theorem trial_iff (S : Grade (E u) p) (L : Flag (Fin p) (ranks E u)) :
    trial Q F u w g sel S L ↔
      outside Q F u w g sel ∧
      ¬ incidentFailure (primalTests rank Q F u w g sel cap)
        (dualTests rank Q F u w g sel cap) S.b L := by
  unfold trial
  rw [prices_iff rank]
  constructor
  · intro pass
    constructor
    · intro i j a b iu ju test ha hb
      simpa only [Function.update_of_ne iu,Function.update_of_ne ju] using pass i j a b test ha hb
    · rintro (⟨t,_,_,⟨i,a,test,ha,ht,rfl,rfl⟩,fail⟩ |
        ⟨t,_,_,⟨j,b,test,ht,hb,rfl,rfl⟩,fail⟩)
      · have adj := test.2.1
        have iu : i ≠ u := by omega
        have ok := pass i u a t test ha ht
        rw [Function.update_of_ne iu,Function.update_of_ne iu,
          Function.update_self,Function.update_self] at ok
        exact ok.not_ge fail
      · have adj := test.2.1
        have ju : j ≠ u := by omega
        have ok := pass u j t b test ht hb
        rw [Function.update_of_ne ju,Function.update_of_ne ju,
          Function.update_self,Function.update_self] at ok
        rw [add_comm] at fail
        exact ok.not_ge fail
  · rintro ⟨rest,pass⟩ i j a b test ha hb
    have adj := test.2.1
    by_cases ju : j = u
    · subst j
      have iu : i ≠ u := by omega
      rw [Function.update_of_ne iu,Function.update_of_ne iu,
        Function.update_self,Function.update_self]
      exact lt_of_not_ge fun fail =>
        pass (Or.inl ⟨b,_,_,⟨i,a,test,ha,hb,rfl,rfl⟩,fail⟩)
    by_cases iu : i = u
    · subst i
      rw [Function.update_of_ne ju,Function.update_of_ne ju,
        Function.update_self,Function.update_self,add_comm]
      exact lt_of_not_ge fun fail =>
        pass (Or.inr ⟨a,_,_,⟨j,b,test,ha,hb,rfl,rfl⟩,fail⟩)
    rw [Function.update_of_ne iu,Function.update_of_ne iu,
      Function.update_of_ne ju,Function.update_of_ne ju]
    exact rest i j a b iu ju test ha hb

theorem trial_original :
    trial Q F u w g sel (Q u) (F u) ↔
      survives (fun i => (Q i).M) (fun i => (Q i).b.equivFun) g sel w F := by
  unfold trial
  rw [Function.update_eq_self,Function.update_eq_self]


def cubicGrade (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (p : ℕ) [Fact p.Prime] :
    Grade V p :=
  ⟨Cubic.cube V,inferInstance,inferInstance,cube_normalized V,(cubeBasis V).baseChange (ZMod p)⟩

variable {M : Submodule ℤ (E u)} [DiscreteTopology M] [IsZLattice ℝ M]
    (h : Normalized M) (hn : ranks E u ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : ranks E u * δ < Real.logb 2 p)
include rank hn pos below cut

/-- A fixed basis works simultaneously for every conditioning of the
other flags and every deletion word. A side with an incomplete list
still obeys the pointwise comparison whenever its test dimension is at
most one. A full test space makes the cubic survival event empty. -/
theorem trial_cover :
    ∃ b : ModBasis M p, ∀ (Q : ∀ i, Grade (E i) p) (F : Flags (Fin p) (ranks E))
        (w : List ℕ) (g : Fin d → ℝ) (sel : Fin d → Prop)
        (cap : ∀ i j : Fin d, sel i → j.val = i.val + 1 → Real.logb 2 p - g i ≤ δ)
        (s : Times (primalTests rank Q F u w g sel cap) (dualTests rank Q F u w g sel cap)),
      (s.h = 0 ∨ s.k = ranks E u ∨
        (((shortLines M δ).ncard = ranks E u ∨ ranks E u - s.h ≤ 1) ∧
         ((shortLines (dual M) δ).ncard = ranks E u ∨ s.k ≤ 1))) →
      ∀ L : Flag (Fin p) (ranks E u),
        trial Q F u w g sel (cubicGrade (E u) p) L →
        trial Q F u w g sel ⟨M,inferInstance,inferInstance,h,b⟩ L := by
  obtain ⟨b,cover⟩ := prefix_cover h (rank u) hn pos below cut
  refine ⟨b,fun R X v z cuts bound s safe L => ?_⟩
  rw [trial_iff rank R X u v z cuts bound,trial_iff rank R X u v z cuts bound]
  exact fun pass => ⟨pass.1,fun fail => pass.2 (cover _ _ s L safe fail)⟩


def gradeEvent :=
  event (fun i => (Q i).M) (fun i => (Q i).b.equivFun) g sel

omit rank hn pos below cut in
private theorem compare_trials (R S : Grade (E u) p)
    (le : ∀ F w L, trial Q F u w g sel R L → trial Q F u w g sel S L) :
    PrimeFlags.NoMore (gradeEvent (Function.update Q u R) g sel)
      (gradeEvent (Function.update Q u S) g sel) := by
  let pass := fun T : ∀ i, Grade (E i) p =>
    survives (fun i => (T i).M) (fun i => (T i).b.equivFun) g sel
  apply compare_history (pass (Function.update Q u R)) (pass (Function.update Q u S))
    (Change.refl _)
  intro w X
  have cmp := le (forget X) w (forget X u)
  unfold trial at cmp
  rw [Function.update_eq_self] at cmp
  exact cmp

include cap in
/-- One-grade replacement on ambient histories with their actual words.
Only selected incident sides need a full list. In ranks at most two
no list-size assumption is needed on either side. -/
theorem replace_full
    (safe : ranks E u ≤ 2 ∨
      ((∀ i : Fin d, sel i → u.val = i.val + 1 → (shortLines M δ).ncard = ranks E u) ∧
       (∀ j : Fin d, sel u → j.val = u.val + 1 → (shortLines (dual M) δ).ncard = ranks E u))) :
    ∃ b : ModBasis M p, ∀ R : ∀ i, Grade (E i) p,
      PrimeFlags.NoMore (gradeEvent (Function.update R u (cubicGrade (E u) p)) g sel)
        (gradeEvent (Function.update R u ⟨M,inferInstance,inferInstance,h,b⟩) g sel) := by
  obtain ⟨b,cover⟩ := trial_cover rank u h hn pos below cut
  refine ⟨b,fun R => compare_trials R u g sel _ _ ?_⟩
  intro F w L
  let s := selectTimes (primalTests rank R F u w g sel cap) (dualTests rank R F u w g sel cap)
  apply cover R F w g sel cap s _ L
  rcases safe with small | ⟨left,right⟩
  · have := s.k_le
    omega
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · rcases s.primal with ⟨_,_,⟨i,_,test,_⟩,_⟩ | last
    · exact Or.inl (left i test.1 test.2.1)
    exact Or.inr (by rw [last,Nat.sub_self]; omega)
  · rcases s.dual with ⟨_,_,⟨j,_,test,_⟩,_⟩ | first
    · exact Or.inl (right j test.1 test.2.1)
    exact Or.inr (by omega)

omit rank hn pos below cut

/-- Compose the single-grade comparisons, replacing each grade once.
The intermediate experiments have the same schedules and sample space. -/
theorem replace_grades (P : ∀ i, Grade (E i) p)
    (step : ∀ (i : Fin d) (R : ∀ j, Grade (E j) p),
      PrimeFlags.NoMore (gradeEvent (Function.update R i (P i)) g sel)
        (gradeEvent (Function.update R i (Q i)) g sel)) :
    PrimeFlags.NoMore (gradeEvent P g sel) (gradeEvent Q g sel) := by
  let mix (s : Finset (Fin d)) (i) := if i ∈ s then Q i else P i
  have compare (s : Finset (Fin d)) :
      PrimeFlags.NoMore (gradeEvent P g sel) (gradeEvent (mix s) g sel) := by
    induction s using Finset.induction_on with
    | empty =>
      have empty : mix ∅ = P := by funext i; simp [mix]
      rw [empty]
      exact FiniteIncidence.chart_noMore (fun i => (P i).M) (fun i => (P i).b.equivFun)
        (fun i => (P i).b.equivFun) g sel
    | @insert i s fresh ih =>
      have before : Function.update (mix s) i (P i) = mix s := by
        have eq : P i = mix s i := by simp [mix,fresh]
        rw [eq,Function.update_eq_self]
      have after : Function.update (mix s) i (Q i) = mix (insert i s) := by
        funext j
        by_cases ji : j = i
        · subst j
          simp [mix]
        simp [mix,ji]
      have next := step i (mix s)
      rw [before,after] at next
      obtain ⟨_,_,a,b,ab⟩ := ih
      obtain ⟨_,_,c,d,cd⟩ := next
      exact ⟨_,_,a,d,ab.trans ((b.unique c).le.trans cd)⟩
  have all : mix Finset.univ = Q := by funext i; simp [mix]
  exact all ▸ compare Finset.univ

include rank cap pos below in
/-- The reverse comparison below the infimum, for arbitrary charts,
in the case of full lists on selected incident sides. Ranks one and
two are exempt from the list hypothesis. -/
theorem full_minimum (N : ∀ i, Submodule ℤ (E i))
    [∀ i, DiscreteTopology (N i)] [∀ i, IsZLattice ℝ (N i)]
    (norm : ∀ i, Normalized (N i)) (bound : ∀ i, ranks E i ≤ n)
    (index : ∀ i, ranks E i * δ < Real.logb 2 p)
    (safe : ∀ u, ranks E u ≤ 2 ∨
      ((∀ i : Fin d, sel i → u.val = i.val + 1 → (shortLines (N u) δ).ncard = ranks E u) ∧
       (∀ j : Fin d, sel u → j.val = u.val + 1 → (shortLines (dual (N u)) δ).ncard = ranks E u)))
    (e : Readout N p) :
    PrimeFlags.NoMore (event (cubes E) (chart (axes E) p) g sel) (event N e g sel) := by
  choose b step using fun i =>
    replace_full rank i g sel cap (norm i) (bound i) pos below (index i) (safe i)
  let target : ∀ i, Grade (E i) p := fun i =>
    ⟨N i,inferInstance,inferInstance,norm i,b i⟩
  obtain ⟨_,_,a,c,ac⟩ := replace_grades target g sel (fun i => cubicGrade (E i) p) step
  obtain ⟨_,_,d,f,df⟩ := FiniteIncidence.chart_noMore N (fun i => (b i).equivFun) e g sel
  exact ⟨_,_,a,f,ac.trans ((c.unique d).le.trans df)⟩

end Persistence.FirstLoss
