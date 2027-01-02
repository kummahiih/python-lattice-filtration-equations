import Persistence.FirstLossCompact
import Persistence.FirstLossCharts
import Persistence.FirstLossBound
import Persistence.Counting

/-!
CCXXX §8. The optimum over all grades is attained. The witness at
the optimum gives a strict loss on genuine histories at every prime
satisfying the upper-bound cutoff. This does not yet exclude earlier
losses on other profiles.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Filter Topology Adaptation

variable {n k p : ℕ} {δ : ℝ}

/-- Allow two sections on the same frame and an arbitrary constraint
on the ambient rank, section rank and equality of the two sections. -/
def pairPrices (n : ℕ) (P : ℕ → ℕ → Prop → Prop) : Set ℝ :=
  {δ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
    (k : ℕ) (v : Fin k → M) (U W : Submodule ℝ E),
      Config n v U δ ∧ Config n v W δ ∧ P k (finrank ℝ W) (W = U)}

/-- Represent all bounded configurations in finitely many integral
charts in each rank. The rank and the original ambient type can vary. -/
theorem bounded_charts (n : ℕ) (B : ℝ) (P : ℕ → ℕ → Prop → Prop) :
    ∃ S : ∀ k, Set (Submodule ℤ (ChartSpace k)), (∀ k, (S k).Finite) ∧
      ∀ δ ∈ pairPrices n P, δ ≤ B → ∃ k ∈ Set.Iic n, ∃ L ∈ S k, ∃ V Z A,
        Realizes n L (axes k) V A δ ∧ Realizes n L (axes k) Z A δ ∧ P k (finrank ℝ Z) (Z = V) := by
  choose S fin cover using fun k => finite_charts k n B
  refine ⟨S,fin,?_⟩
  rintro δ ⟨E,ag,ip,fd,ms,bs,M,d,l,k,v,U,W,c,g,prop⟩ le
  obtain ⟨L,hL,N,d',l',w,A,V,h,hw,c',extra⟩ := cover k E ag ip fd ms bs M d l v U δ c le
  obtain ⟨Z,cZ,rk,same⟩ := extra W g
  refine ⟨k,c.upper,L,hL,V,Z,A,⟨N,d',l',w,h,hw,c'⟩,⟨N,d',l',w,h,hw,cZ⟩,?_⟩
  rwa [rk,propext same]

theorem pairPrices_closed (n : ℕ) (P : ℕ → ℕ → Prop → Prop) : IsClosed (pairPrices n P) := by
  apply IsSeqClosed.isClosed
  intro u δ mem t
  obtain ⟨B,hB⟩ := t.bddAbove_range
  have cap (i) : u i ≤ B := hB (Set.mem_range_self i)
  obtain ⟨S,fin,cover⟩ := bounded_charts n B P
  obtain ⟨k,_,φ,hφ,r⟩ := finite_choice_subseq (Set.finite_Iic n)
    (fun i => cover _ (mem i) (cap i))
  obtain ⟨L,_,ψ,hψ,s⟩ := finite_choice_subseq (fin k) r
  obtain ⟨V,Z,A,c,g,prop⟩ :=
    chart_limit ((t.comp hφ).comp hψ) (fun i => cap (φ (ψ i))) s
  obtain ⟨M,d,l,v,h,j⟩ := c.common g
  refine ⟨ChartSpace k,_,_,_,_,_,M,d,l,k,v,_,_,h,j,?_⟩
  have same := (map_injective_of_injective (f := A.toLinearMap) A.injective).eq_iff
    (a := Z) (b := V)
  rwa [← (Z.equivMapOfInjective A.toLinearMap A.injective).finrank_eq,propext same]

theorem feasible_closed (n : ℕ) : IsClosed (feasible n) := by
  suffices feasible n = pairPrices n (fun _ _ _ => True) by rw [this]; exact pairPrices_closed _ _
  ext δ
  constructor
  · rintro ⟨E,ag,ip,fd,ms,bs,M,d,l,k,v,U,c⟩
    exact ⟨E,ag,ip,fd,ms,bs,M,d,l,k,v,U,U,c,c,trivial⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,c,_⟩
  exact c.mem

/-- An actual normalized lattice, independent primitive vectors and
a nonzero rational section missing their lines realize the infimum. -/
theorem rho_minimum (hn : 1 < n) : IsLeast (feasible n) (rho n) := by
  have ne : (feasible n).Nonempty := by
    let : Fact (1 < n) := ⟨hn⟩
    let : Fact (0 ≤ Deformation.wall n) := ⟨(Deformation.wall_pos hn).le⟩
    exact ⟨_,(wall_config hn le_rfl).mem⟩
  exact ⟨(feasible_closed n).csInf_mem ne ⟨_,bounded n⟩,
    fun _ h => csInf_le ⟨_,bounded n⟩ h⟩

/-- The probability loss occurs at the geometric minimum itself. -/
theorem endpoint [Fact p.Prime] (hn : 1 < n) (cut : (n : ℝ) * rho n < Real.logb 2 p) :
    IsLeast (losses p n) (rho n) ∧ rho n ∈ counterexamples p n := by
  obtain ⟨E,ag,ip,fd,ms,bs,M,d,l,k,v,U,c⟩ := (rho_minimum hn).1
  have hit := c.loss (upper_bounds c.lower c.upper).2.1 cut
  refine ⟨⟨hit,?_⟩,loss_is_counterexample hit⟩
  rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,c',_⟩
  exact c'.bound

theorem large_prime_cut (hn : 1 < n) (large : 32 * n * Counting.B n ^ 2 < (p : ℝ)) :
    (n : ℝ) * rho n < Real.logb 2 p := by
  have pn : (1:ℝ) < n := by exact_mod_cast hn
  have log := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) pn.le
  have one : 1 ≤ Counting.B n := by
    unfold Counting.B
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have np : (n : ℝ) < p := lt_of_le_of_lt (by
    exact (show (n:ℝ) ≤ 32 * n by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one))) large
  obtain ⟨pos,le,_⟩ := upper_bounds hn le_rfl
  have small := Deformation.threshold_lt hn
  have cmp := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans pn) np
  nlinarith only [small,cmp,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos,
    mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) n)]

theorem large_prime_endpoint [Fact p.Prime] (hn : 1 < n)
    (large : 32 * n * Counting.B n ^ 2 < (p : ℝ)) :
    rho n ∈ counterexamples p n :=
  (endpoint hn (large_prime_cut hn large)).2

end Persistence.FirstLoss
