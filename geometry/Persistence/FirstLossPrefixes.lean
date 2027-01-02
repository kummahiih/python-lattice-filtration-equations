import Persistence.FirstLossLines

/-!
CCXXX §8. Fix the word and the other grades. At a prefix the opposite
endpoint contributes a fixed nonnegative cost to a test. Keep all such
tests, even when several prefixes use the same local deletion count.
The two selected counts are independent of the flag being varied.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Cubic FiniteIncidence LatticeFiltration AdaptiveFlags
open scoped TensorProduct

/-- A test records the local deletion count, the opposite endpoint
cost and the allowance at the incident cut. A missing side has no tests. -/
structure PrefixTests (m : ℕ) (δ : ℝ) where
  test : ℕ → ℝ → ℝ → Prop
  bound : ∀ t c θ, test t c θ → t ≤ m ∧ 0 ≤ c ∧ θ ≤ δ

variable {m n : ℕ} {δ : ℝ}

def PrefixTests.eligible (A : PrefixTests m δ) (t : ℕ) :=
  ∃ c θ, A.test t c θ ∧ c ≤ θ

def PrefixTests.fails (A : PrefixTests m δ) (s : ℕ → ℝ) :=
  ∃ t c θ, A.test t c θ ∧ c + s t ≤ θ

/-- When no prefix is eligible we select the empty primal or dual
test space, at counts m and zero respectively. -/
structure Times (A D : PrefixTests m δ) where
  h : ℕ
  k : ℕ
  h_le : h ≤ m
  k_le : k ≤ m
  primal : A.eligible h ∨ h = m
  dual : D.eligible k ∨ k = 0
  first : ∀ t, A.eligible t → h ≤ t
  last : ∀ t, D.eligible t → t ≤ k

def selectTimes (A D : PrefixTests m δ) : Times A D := by
  classical
  have ex : ∃ t, A.eligible t ∨ t = m := ⟨m,Or.inr rfl⟩
  let k := Nat.findGreatest D.eligible m
  refine ⟨Nat.find ex,k,Nat.find_min' ex (Or.inr rfl),Nat.findGreatest_le m,
    Nat.find_spec ex,?_,fun t ht => Nat.find_min' ex (Or.inl ht),?_⟩
  · by_cases eq : k = 0
    · exact Or.inr eq
    exact Or.inl (Nat.findGreatest_of_ne_zero rfl eq)
  · rintro t ⟨c,θ,test,ok⟩
    exact Nat.le_findGreatest (D.bound _ _ _ test).1 ⟨c,θ,test,ok⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {p : ℕ} [Fact p.Prime] {A D : PrefixTests (finrank ℝ E) δ}

def incidentFailure (A D : PrefixTests (finrank ℝ E) δ) (b : ModBasis M p)
    (F : Flag (Fin p) (finrank ℝ E)) :=
  A.fails (fun t => outgoing (preimageGrade (residualSpace b.equivFun F t)) ⊥) ∨
  D.fails (fun t => outgoing (preimageGrade
    (Persistence.annihilator (residualSpace b.equivFun F t))) ⊥)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DiscreteTopology M] [IsZLattice ℝ M] in
private theorem nested_residual (b : ModBasis M p) (F : Flag (Fin p) (finrank ℝ E))
    {i j : ℕ} (le : i ≤ j) :
    residualSpace b.equivFun F j ≤ residualSpace b.equivFun F i := by
  obtain ⟨X,rfl⟩ := toFlag_onto F
  exact fun _ hx a ha => hx a (Nat.lt_of_lt_of_le ha le)

private theorem lift_failure (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (T : PrefixTests (finrank ℝ E) δ)
    (W : ℕ → Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (j : ℕ)
    (sub : ∀ t, T.eligible t → W t ≤ W j)
    (bad : T.fails (fun t => outgoing (preimageGrade (W t)) ⊥)) :
    outgoing (preimageGrade (W j)) ⊥ ≤ δ := by
  obtain ⟨t,c,θ,test,fail⟩ := bad
  have hp := (Fact.out : p.Prime)
  have nonneg := first_nonneg h (preimage_between hp (W t)) rank
  obtain ⟨_,hc,le⟩ := T.bound t c θ test
  have inc := sub t ⟨c,θ,test,by linarith⟩
  obtain ⟨U,hu,nz,cheap,hit⟩ := (cheap_residual h hp (W t) rank pos cut).mp (by linarith)
  exact (cheap_residual h hp (W j) rank pos cut).mpr ⟨U,hu,nz,cheap,hit.trans inc⟩

/-- Ignoring the cost already spent by the other endpoint gives a
necessary condition on any shape. Both sides use one and the same flag. -/
theorem Times.necessary (s : Times A D) (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (b : ModBasis M p) (F : Flag (Fin p) (finrank ℝ E)) (bad : incidentFailure A D b F) :
    outgoing (preimageGrade (residualSpace b.equivFun F s.h)) ⊥ ≤ δ ∨
    outgoing (preimageGrade (Persistence.annihilator (residualSpace b.equivFun F s.k))) ⊥ ≤ δ := by
  rcases bad with primal | other
  · exact Or.inl (lift_failure h rank pos cut A (residualSpace b.equivFun F) s.h
      (fun t ht => nested_residual b F (s.first t ht)) primal)
  · exact Or.inr (lift_failure (normalized_dual h) rank pos cut D
      (fun t => Persistence.annihilator (residualSpace b.equivFun F t)) s.k
      (fun t ht => comap_mono (dualAnnihilator_anti (nested_residual b F (s.last t ht)))) other)

/-- A cubic grade has no higher-rank contribution anywhere below the
geometric obstruction. This uses the circuit cut only to identify its
full line list. -/
theorem cube_axis_below (b : Basis (Fin (finrank ℝ E)) ℤ M)
    (orth : Orthonormal ℝ (fun i => (b i : E))) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (low : outgoing (preimageGrade W) ⊥ ≤ δ) : ∃ i, reduce p (b i) ∈ W := by
  have sm : 2 ≤ finrank ℝ E → δ < 1 / 2 := by
    intro two
    have lt := below_circuits hn below 2 le_rfl two
    rw [show circuitConstant 2 = cTwo by norm_num [circuitConstant,cTwo]] at lt
    linarith only [lt,constants.2.1,constants.2.2]
  obtain ⟨axes,_,_,size,_⟩ := full_lists orth pos sm
  rcases (residual_cases (normalized orth) rank hn pos below cut W).mp low with
    ⟨i,inc⟩ | ⟨lt,_⟩
  · obtain ⟨j,hj⟩ := axes.le i.property
    rw [← hj,line_inside orth,baseChange_span,Set.image_singleton,span_singleton_le_iff_mem] at inc
    exact ⟨j,inc⟩
  · exact (lt.ne size).elim

/-- Exact failure of the cubic replacement is the union of the two
coordinate hits. No independence of the two sides is required. -/
theorem Times.cubic (s : Times A D) (b : Basis (Fin (finrank ℝ E)) ℤ M)
    (orth : Orthonormal ℝ (fun i => (b i : E))) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (F : Flag (Fin p) (finrank ℝ E)) :
    incidentFailure A D (b.baseChange (ZMod p)) F ↔
      (∃ i, F.val s.h (axis i)) ∨
      (∃ i, AdaptiveFlags.annihilator (F.val s.k) (axis i)) := by
  constructor
  · intro bad
    rcases s.necessary (normalized orth) rank pos cut _ F bad with low | low
    · obtain ⟨i,hi⟩ := cube_axis_below b orth rank hn pos below cut _ low
      rw [residual_mem,Cubic.code_axis] at hi
      exact Or.inl ⟨i,hi⟩
    obtain ⟨c,paired,same⟩ := Cubic.dual_basis orth
    have hc : Orthonormal ℝ (fun i => (c i : E)) := by rwa [funext same]
    obtain ⟨i,hi⟩ := cube_axis_below c hc rank hn pos below cut _ low
    exact Or.inr ⟨i,(Cubic.dual_axis b c paired F s.k i).mp hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · rcases s.primal with ⟨c,θ,test,ok⟩ | last
      · have zero := (primal_zero b orth rank F s.h).mpr ((coordinate_iff _).mpr ⟨i,hi⟩)
        exact Or.inl ⟨s.h,c,θ,test,(add_le_of_nonpos_right zero).trans ok⟩
      have inc := (primal_axis_iff (b.baseChange (ZMod p)) F s.h i).mpr hi
      rw [last,residual_last,span_singleton_le_iff_mem,mem_bot] at inc
      exact ((b.baseChange (ZMod p)).ne_zero i inc).elim
    · rcases s.dual with ⟨c,θ,test,ok⟩ | first
      · have zero := (dual_zero b orth rank F s.k).mpr ((coordinate_iff _).mpr ⟨i,hi⟩)
        exact Or.inr ⟨s.k,c,θ,test,(add_le_of_nonpos_right zero).trans ok⟩
      have inc := (dual_axis_iff (b.baseChange (ZMod p)) F s.k i).mpr hi
      rw [first,residual_zero,dualAnnihilator_top,span_singleton_le_iff_mem,mem_bot] at inc
      exact ((b.baseChange (ZMod p)).dualBasis.ne_zero i inc).elim

/-- One chart and both injections are fixed before the word and the
opposite endpoint costs are specified. The two higher-rank events are
charged only on sides with a missing axis and space for an extra section. -/
theorem prefix_reduction (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    ∃ (b : ModBasis M p) (f : shortLines M δ ↪ Fin (finrank ℝ E))
        (g : shortLines (dual M) δ ↪ Fin (finrank ℝ E)),
    ∀ (A D : PrefixTests (finrank ℝ E) δ) (s : Times A D) (F : Flag (Fin p) (finrank ℝ E)),
      incidentFailure A D b F →
      (∃ i, F.val s.h (axis (f i))) ∨
      (∃ i, AdaptiveFlags.annihilator (F.val s.k) (axis (g i))) ∨
      ((∃ j, j ∉ Set.range f) ∧ 2 ≤ finrank ℝ E - s.h ∧
        HigherHit M δ (residualSpace b.equivFun F s.h)) ∨
      ((∃ j, j ∉ Set.range g) ∧ 2 ≤ s.k ∧
        HigherHit (dual M) δ (Persistence.annihilator (residualSpace b.equivFun F s.k))) := by
  obtain ⟨b,f,g,both⟩ := joint_endpoints h rank hn pos below cut
  refine ⟨b,f,g,fun A D s F bad => ?_⟩
  rcases s.necessary h rank pos cut b F bad with primal | other
  · rcases (both F s.h).1.mp primal with hit | ⟨miss,high⟩
    · exact Or.inl hit
    refine Or.inr (Or.inr (Or.inl ⟨miss,?_,high⟩))
    obtain ⟨r,lo,le,_⟩ := high
    rw [residual_rank b.equivFun F s.h_le] at le
    exact lo.trans le
  · rcases (both F s.k).2.mp other with hit | ⟨miss,high⟩
    · exact Or.inr (Or.inl hit)
    refine Or.inr (Or.inr (Or.inr ⟨miss,?_,high⟩))
    obtain ⟨r,lo,le,_⟩ := high
    exact (lo.trans le).trans_eq (dual_rank b.equivFun (perfectPair M p) F s.k_le)

/-- In the absence of competing higher-rank hits the comparison is
pointwise. A full test space on either side suffices on its own. -/
theorem prefix_cover (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    ∃ b : ModBasis M p,
    ∀ (A D : PrefixTests (finrank ℝ E) δ) (s : Times A D) (F : Flag (Fin p) (finrank ℝ E)),
      (s.h = 0 ∨ s.k = finrank ℝ E ∨
        (((shortLines M δ).ncard = finrank ℝ E ∨ finrank ℝ E - s.h ≤ 1) ∧
         ((shortLines (dual M) δ).ncard = finrank ℝ E ∨ s.k ≤ 1))) →
      incidentFailure A D b F → incidentFailure A D ((cubeBasis E).baseChange (ZMod p)) F := by
  obtain ⟨b,f,g,reduce⟩ := prefix_reduction h rank hn pos below cut
  refine ⟨b,fun A D s F safe bad => ?_⟩
  apply (s.cubic (cubeBasis E) (cube_orthonormal E) rank hn pos below cut F).mpr
  have positive := finrank_lt_finrank_of_lt rank
  rw [finrank_bot,finrank_top] at positive
  let i : Fin (finrank ℝ E) := ⟨0,positive⟩
  rcases safe with full | full | ⟨left,right⟩
  · refine Or.inl ⟨i,(primal_axis_iff b F s.h i).mp ?_⟩
    rw [full,residual_zero]
    exact le_top
  · refine Or.inr ⟨i,(dual_axis_iff b F s.k i).mp ?_⟩
    rw [full,residual_last,dualAnnihilator_bot]
    exact le_top
  rcases reduce A D s F bad with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨miss,lo,_⟩ | ⟨miss,lo,_⟩
  · exact Or.inl ⟨f j,hj⟩
  · exact Or.inr ⟨g j,hj⟩
  · have := (missing_axis f).mpr miss
    omega
  · have := (missing_axis g).mpr miss
    omega

end Persistence.FirstLoss
