import Persistence.FirstLossRadius
import Persistence.Affordable
import Persistence.Counting

/-!
CCXXX §8. The role of the short lines in a single grade.
A cheap section missing a full list realizes the geometric obstruction.
Below that obstruction, the additional hits require both a missing
coordinate and a residual space of dimension at least two.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Cubic FiniteIncidence
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {δ : ℝ} {n : ℕ} {U : Submodule ℝ E}

omit [DiscreteTopology M] [IsZLattice ℝ M] in
private theorem higher_rank (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ δ * dim U)
    (miss : ∀ i : shortLines M δ, ¬ i.val ≤ U) : 2 ≤ finrank ℝ U := by
  have pos := finrank_lt_finrank_of_lt nz
  rw [finrank_bot] at pos
  by_contra low
  have one : finrank ℝ U = 1 := by omega
  exact miss ⟨U,hu,one,by simpa [dim,one] using cheap⟩ le_rfl

/-- Choose one primitive representative of each short line. The circuit
bound gives independence, even if the resulting frame has nontrivial
index. The conclusion also applies at the wall when the circuit bounds
there are strict. -/
theorem config_of_full_list (h : Normalized M) (hn : finrank ℝ E ≤ n)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (size : (shortLines M δ).ncard = finrank ℝ E)
    (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ δ * dim U)
    (miss : ∀ i : shortLines M δ, ¬ i.val ≤ U) :
    ∃ v : Fin (finrank ℝ E) → M, Config n v U δ := by
  classical
  let : Fintype (shortLines M δ) := (ShortLines.finite_lines M δ).fintype
  let e : Fin (finrank ℝ E) ≃ shortLines M δ :=
    (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard,size])).symm
  obtain ⟨v,ne,sp,prim,len,diff⟩ := ShortLines.representatives M δ
  have li := ShortLines.independent h small ne diff len
  refine ⟨fun i => v (e i), (higher_rank hu nz cheap miss).trans U.finrank_le,
    hn,rfl,h,li.comp e e.injective,?_,?_,hu,nz,?_,cheap⟩
  · intro i
    rw [sp,prim]
  · intro i
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (norm_pos_iff.mpr (ne (e i)))).mpr (len _)
  · intro i mem
    apply miss (e i)
    rw [← sp]
    exact (span_singleton_le_iff_mem _ _).mpr mem

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem below_circuits (hn : finrank ℝ E ≤ n) (below : δ < rho n) :
    ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j :=
  fun _ hj le => below.trans_le (upper_bounds hj (le.trans hn)).2.2

/-- This argument uses the infimum directly, without assuming that
the minimum is attained. -/
theorem section_of_full_list (h : Normalized M) (hn : finrank ℝ E ≤ n)
    (below : δ < rho n) (size : (shortLines M δ).ncard = finrank ℝ E)
    (hu : Full M U) (nz : ⊥ < U) (cheap : cost M U ≤ δ * dim U) :
    ∃ i : shortLines M δ, i.val ≤ U := by
  by_contra! miss
  obtain ⟨_,c⟩ := config_of_full_list h hn (below_circuits hn below) size hu nz cheap miss
  exact below.not_ge c.bound

variable {p : ℕ} [Fact p.Prime]

/-- Only sections missing every short line can contribute a new hit.
The upper rank bound refers to the very residual space being tested. -/
def HigherHit (M : Submodule ℤ E) (δ : ℝ) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :=
  ∃ r, 2 ≤ r ∧ r ≤ finrank (ZMod p) W ∧ ∃ U, Counting.Cheap M r δ U ∧
    (∀ i : shortLines M δ, ¬ i.val ≤ U) ∧ (inside M U).baseChange (ZMod p) ≤ W

/-- Exact single-endpoint test below the geometric obstruction. The
second alternative is impossible for a full list, the zero space,
or a test space of dimension one. -/
theorem residual_cases (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    outgoing (preimageGrade W) ⊥ ≤ δ ↔
      (∃ i : shortLines M δ, (inside M i.val).baseChange (ZMod p) ≤ W) ∨
      ((shortLines M δ).ncard < finrank ℝ E ∧ HigherHit M δ W) := by
  have hp := (Fact.out : p.Prime)
  constructor
  · intro low
    obtain ⟨U,hu,nz,cheap,hit⟩ := (cheap_residual h hp W rank pos cut).mp low
    by_cases has : ∃ i : shortLines M δ, i.val ≤ U
    · obtain ⟨i,sub⟩ := has
      have inc : inside M i.val ≤ inside M U := fun x hx => sub (show (x : E) ∈ i.val from hx)
      exact Or.inl ⟨i,(baseChange_mono _ inc).trans hit⟩
    have miss := not_exists.mp has
    have lt : (shortLines M δ).ncard < finrank ℝ E := by
      apply lt_of_le_of_ne (ShortLines.line_count h (below_circuits hn below))
      exact fun eq => has (section_of_full_list h hn below eq hu nz cheap)
    have le := finrank_mono hit
    rw [reduction_rank hu hp] at le
    exact Or.inr ⟨lt,_,higher_rank hu nz cheap miss,le,U,
      ⟨hu,rfl,by rw [mul_comm]; exact cheap⟩,miss,hit⟩
  · rintro (⟨i,inc⟩ | ⟨_,r,lo,_,U,⟨hu,dimU,bound⟩,_,inc⟩)
    · exact (cheap_axis h rank cut i.property inc).trans i.property.2.2
    have nz : ⊥ < U := bot_lt_iff_ne_bot.mpr fun eq => by
      rw [eq,finrank_bot] at dimU
      omega
    exact (cheap_residual h hp W rank pos cut).mpr
      ⟨U,hu,nz,by rw [dim,dimU,mul_comm]; exact bound,inc⟩

/-- For dimensions zero and one the line test alone suffices at any
allowance below the index cutoff, independently of the geometric radius. -/
theorem residual_small (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (low : finrank (ZMod p) W ≤ 1) :
    outgoing (preimageGrade W) ⊥ ≤ δ ↔
      ∃ i : shortLines M δ, (inside M i.val).baseChange (ZMod p) = W := by
  have hp := (Fact.out : p.Prime)
  constructor
  · intro test
    obtain ⟨U,hu,nz,cheap,inc⟩ := (cheap_residual h hp W rank pos cut).mp test
    have le := finrank_mono inc
    have size := reduction_rank hu hp
    have lo := finrank_lt_finrank_of_lt nz
    rw [finrank_bot] at lo
    have one : finrank ℝ U = 1 := by omega
    have eq := eq_of_le_of_finrank_eq inc (size.trans (show finrank ℝ U = finrank (ZMod p) W by omega))
    exact ⟨⟨U,hu,one,by simpa [dim,one] using cheap⟩,eq⟩
  · rintro ⟨i,eq⟩
    exact (cheap_axis h rank cut i.property eq.le).trans i.property.2.2

theorem missing_axis (f : shortLines M δ ↪ Fin (finrank ℝ E)) :
    (shortLines M δ).ncard < finrank ℝ E ↔ ∃ j, j ∉ Set.range f := by
  classical
  let : Fintype (shortLines M δ) := (ShortLines.finite_lines M δ).fintype
  constructor
  · intro lt
    by_contra! all
    have onto : Function.Surjective f := fun j => all j
    have ge := Fintype.card_le_of_surjective f onto
    rw [Set.fintypeCard_eq_ncard,Fintype.card_fin] at ge
    exact lt.not_ge ge
  · rintro ⟨j,hj⟩
    have le := Fintype.card_le_of_injective f f.injective
    rw [Set.fintypeCard_eq_ncard,Fintype.card_fin] at le
    exact lt_of_le_of_ne le fun eq => hj (axes_onto eq f j)

open LatticeFiltration AdaptiveFlags

/-- All hits at one endpoint, expressed in the common flag coordinates.
The missing axis is determined by the list, independently of the flag. -/
def AxisOrHigher (M : Submodule ℤ E) (δ : ℝ)
    (f : shortLines M δ ↪ Fin (finrank ℝ E))
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (test : Fin (finrank ℝ E) → Prop) :=
  (∃ i, test (f i)) ∨ ((∃ j, j ∉ Set.range f) ∧ HigherHit M δ W)

/-- One coordinate basis works for the primal residual spaces and the
dual annihilators of every prefix of every flag. In particular the
two tests can be used at different times on the same flag. -/
theorem joint_endpoints (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (hn : finrank ℝ E ≤ n) (pos : 0 ≤ δ) (below : δ < rho n)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    ∃ (b : ModBasis M p) (f : shortLines M δ ↪ Fin (finrank ℝ E))
        (g : shortLines (dual M) δ ↪ Fin (finrank ℝ E)),
    ∀ (F : Flag (Fin p) (finrank ℝ E)) (k : ℕ),
      let W := residualSpace b.equivFun F k
      (outgoing (preimageGrade W) ⊥ ≤ δ ↔ AxisOrHigher M δ f W (fun i => F.val k (axis i))) ∧
      (outgoing (preimageGrade (Persistence.annihilator W)) ⊥ ≤ δ ↔
        AxisOrHigher (dual M) δ g (Persistence.annihilator W)
          (fun i => AdaptiveFlags.annihilator (F.val k) (axis i))) := by
  obtain ⟨b,f,g,hf,hg⟩ := ShortLines.line_coordinates h pos (below_circuits hn below) cut
  refine ⟨b,f,g,fun F k => ?_⟩
  intro W
  constructor
  · rw [residual_cases h rank hn pos below cut,AxisOrHigher,missing_axis f]
    apply or_congr_left
    exact exists_congr fun i => by rw [hf]; exact primal_axis_iff b F k _
  · rw [residual_cases (normalized_dual h) rank hn pos below cut,AxisOrHigher,missing_axis g]
    apply or_congr_left
    apply exists_congr
    intro i
    change (inside (dual M) i.val).baseChange (ZMod p) ≤
      W.dualAnnihilator.comap (perfectPair M p).toLinearMap ↔ _
    rw [← map_le_iff_le_comap,hg]
    exact dual_axis_iff b F k _

end Persistence.FirstLoss
