import Persistence.FirstLossLines
import Persistence.FirstLossDualHits

/-!
CCXXX §8. Sum the competing higher-rank terms over actual cheap
sections. There is no independence hypothesis on the section hits.
The individual containment estimate belongs to the flag calculation.
-/
noncomputable section
namespace Persistence.FirstLoss
open Finset Module Submodule Adaptation Counting
open scoped TensorProduct

private theorem series {q : ℝ} (pos : 0 ≤ q) (small : 2*q ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, q ^ (i+2) ≤ 2*q^2 := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp only [show ∀ i : ℕ, i + 1 + 2 = i + 2 + 1 by intro i; omega,
      pow_succ _ (_+2),← sum_mul,zero_add]
    nlinarith only [mul_le_mul_of_nonneg_right ih pos,
      mul_le_mul_of_nonneg_left small (sq_nonneg q)]

theorem higher_sum {n p u : ℕ} (hn : 2 ≤ n) (hu : 1 ≤ u)
    (large : 32 * n * B n ^ 2 < (p : ℝ)) (m : ℕ) :
    ∑ i ∈ range m, (B n / (p:ℝ)^u) ^ (i+2) < 1 / (4 * (p:ℝ)^u) := by
  have pn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have one : 1 ≤ B n := by
    have := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (one_le_two.trans pn)
    unfold B
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have cut : 8 * B n ^ 2 < (p:ℝ) := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith : (8:ℝ) ≤ 32*n) (sq_nonneg _)) large
  have hp : (1:ℝ) ≤ p := by nlinarith
  have high := cut.trans_le (le_self_pow₀ hp (by omega : u ≠ 0))
  have pos : 0 < (p : ℝ)^u := pow_pos (zero_lt_one.trans_le hp) _
  have small : 2 * (B n / (p:ℝ)^u) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pos]
    nlinarith
  refine (series (div_nonneg (zero_le_one.trans one) pos.le) small m).trans_lt ?_
  rw [div_pow,← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right high pos]

private theorem union_bound {X ι : Type} (s : Finset ι) (D : ι → Set X) (f : ι → ℝ)
    (bound : ∀ i ∈ s, ((D i).ncard : ℝ) ≤ f i) :
    ((⋃ i ∈ s, D i).ncard : ℝ) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    refine le_trans (Nat.cast_le.mpr (Set.ncard_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (bound i (mem_insert_self _ _))
      (ih fun j hj => bound j (mem_insert_of_mem hj))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {p n u : ℕ} [Fact p.Prime] {δ : ℝ}

/-- Count only outcomes containing a higher-rank witness. It suffices
to know single-subspace bounds for the same finite experiment. -/
theorem higher_bound {X : Type} [Finite X]
    (W : X → Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (h : Normalized M)
    (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n) (hu : 1 ≤ u) (cap : δ ≤ rho n)
    (large : 32 * n * B n ^ 2 < (p : ℝ)) {F : ℝ} (pos : 0 < F)
    (single : ∀ U : Submodule (ZMod p) (ZMod p ⊗[ℤ] M),
      ({x | U ≤ W x}.ncard : ℝ) ≤ F / ((p:ℝ)^u) ^ finrank (ZMod p) U) :
    ({x | HigherHit M δ (W x)}.ncard : ℝ) < F / (4 * (p:ℝ)^u) := by
  classical
  have cheap := cheap_sections (δ:=δ) h hn hm
  have budget (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ n) :
      δ ≤ 1 / (2 * (j:ℝ)) * Real.logb 2 ((j:ℝ)^j / (j + 1 : ℝ)^(j-1)) := by
    rw [one_div,inv_mul_eq_div]
    exact cap.trans (upper_bounds lo hi).2.2
  let S (i : ℕ) := (cheap (i+2) budget).1.toFinset
  let D (U : Submodule ℝ E) := {x | (inside M U).baseChange (ZMod p) ≤ W x}
  let H (i : ℕ) := ⋃ U ∈ S i, D U
  have cover : {x | HigherHit M δ (W x)} ⊆ ⋃ i ∈ range n, H i := by
    rintro x ⟨r,lo,_,U,hU,_,le⟩
    have hi := hU.2.1.ge.trans (U.finrank_le.trans hm)
    apply Set.mem_iUnion₂.mpr
    refine ⟨r-2,mem_range.mpr (by omega),Set.mem_iUnion₂.mpr ⟨U,?_,le⟩⟩
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.sub_add_cancel lo]
    exact hU
  have per (i : ℕ) (_ : i ∈ range n) :
      ((H i).ncard : ℝ) ≤ (B n / (p:ℝ)^u)^(i+2) * F := by
    let a := F / ((p:ℝ)^u) ^ (i+2)
    have step (U : Submodule ℝ E) (mem : U ∈ S i) : ((D U).ncard : ℝ) ≤ a := by
      have c : Cheap M (i+2) δ U := by simpa [S] using mem
      have t := single ((inside M U).baseChange (ZMod p))
      rw [reduction_rank c.1 Fact.out,c.2.1] at t
      exact t
    refine (union_bound (S i) D (fun _ => a) step).trans ?_
    rw [sum_const,nsmul_eq_mul,show (B n / (p:ℝ)^u)^(i+2) * F = B n ^ (i+2) * a by unfold a; rw [div_pow]; ring]
    have cnt : ((S i).card : ℝ) ≤ B n ^ (i+2) := by
      unfold S
      rw [← Set.ncard_eq_toFinset_card _ (cheap (i+2) budget).1]
      exact (cheap _ budget).2
    exact mul_le_mul_of_nonneg_right cnt (by unfold a; positivity)
  have mass := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard cover)
  refine lt_of_le_of_lt (mass.trans (union_bound (range n) H
    (fun i => (B n / (p:ℝ)^u)^(i+2) * F) per)) ?_
  rw [← sum_mul,show F / (4 * (p:ℝ)^u) = 1 / (4 * (p:ℝ)^u) * F by ring]
  exact mul_lt_mul_of_pos_right (higher_sum hn hu large n) pos

open LatticeFiltration FlagRepresentatives FiniteIncidence

/-- A union bound over all cheap sections of rank at least two on
actual chains, at any positive codimension. -/
theorem higher_hits {m : ℕ} (e : FiniteIncidence.Coord p m (ZMod p ⊗[ℤ] M))
    (h : Normalized M) (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n) (hu : 1 ≤ u) (le : u ≤ m)
    (cap : δ ≤ rho n) (large : 32 * n * B n ^ 2 < (p : ℝ)) :
    ({L : Chain p m | HigherHit M δ (residualSpace e (observe (prime p) L) u)}.ncard : ℝ)
      < (PrimeFlags.flags p m : ℝ) / (4 * (p:ℝ)^u) := by
  let _ : Finite (Chain p m) := by
    obtain ⟨xs,_,all,_⟩ := (PrimeFlags.all_fin (prime p) m).card
    exact (Set.finite_coe_iff (s := {x | PrimeFlags.Valid p (Fin m) x})).mpr
      (xs.finite_toSet.subset fun x h => (all x).mpr h)
  exact higher_bound (fun L => residualSpace e (observe (prime p) L) u)
    h hn hm hu cap large (by exact_mod_cast PrimeFlags.flags_positive (prime p) m)
    (fun U => hit_bound e le U rfl)

/-- The competing witnesses on the dual side, on the very same
chain space. The codimension here is m-u. -/
theorem dual_higher_hits {m : ℕ} (e : FiniteIncidence.Coord p m (ZMod p ⊗[ℤ] M))
    (h : Normalized M) (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n) (hu : u < m)
    (cap : δ ≤ rho n) (large : 32 * n * B n ^ 2 < (p : ℝ)) :
    ({L : Chain p m | HigherHit (dual M) δ (Persistence.annihilator
      (residualSpace e (observe (prime p) L) u))}.ncard : ℝ)
      < (PrimeFlags.flags p m : ℝ) / (4 * (p:ℝ)^(m-u)) := by
  let _ : Finite (Chain p m) := by
    obtain ⟨xs,_,all,_⟩ := (PrimeFlags.all_fin (prime p) m).card
    exact (Set.finite_coe_iff (s := {x | PrimeFlags.Valid p (Fin m) x})).mpr
      (xs.finite_toSet.subset fun x h => (all x).mpr h)
  exact higher_bound (fun L => Persistence.annihilator (residualSpace e (observe (prime p) L) u))
    (normalized_dual h) hn hm (by omega : 1 ≤ m-u) cap large
    (by exact_mod_cast PrimeFlags.flags_positive (prime p) m)
    (fun U => dual_hit_bound e hu.le U rfl)

end Persistence.FirstLoss
