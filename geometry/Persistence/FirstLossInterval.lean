import Persistence.FirstLossActive
import Persistence.FirstLossAttainment
import Persistence.FirstLossUnique

/-!
CCXXX §9.2. Compactness excludes a second exceptional section or a
different rank throughout a positive interval once they have been
excluded at the endpoint. No prime is used in this argument.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Filter Topology Adaptation Deformation

variable {n k : ℕ} {δ : ℝ}

/-- The two sections can coincide. Repeating one tests its rank. -/
def isolatedPlanes (n : ℕ) (δ : ℝ) : Prop :=
  δ ∉ pairPrices n (fun k r same => ¬(k = n ∧ r + 1 = k ∧ same))

theorem isolatedPlanes.apply (h : isolatedPlanes n δ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {v : Fin k → M} {U W : Submodule ℝ E} (c : Config n v U δ) (d : Config n v W δ) :
    k = n ∧ finrank ℝ W + 1 = k ∧ W = U := by
  by_contra bad
  exact h ⟨E,_,_,_,_,_,M,inferInstance,inferInstance,k,v,U,W,c,d,bad⟩

theorem isolatedPlanes.open_set (n : ℕ) : IsOpen {δ | isolatedPlanes n δ} :=
  (pairPrices_closed n (fun k r same => ¬(k = n ∧ r + 1 = k ∧ same))).isOpen_compl

/-- All the stated bounds hold on one interval. In particular its
length can be chosen before the prime or any lattices are specified. -/
theorem isolatedPlanes.interval (h : isolatedPlanes n δ)
    (small : 2 * n * δ < Real.logb 2 n)
    (circuits : ∀ j, 2 ≤ j → j ≤ n → δ < circuitConstant j) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ico δ (δ + η),
      isolatedPlanes n t ∧ 2 * n * t < Real.logb 2 n ∧
        ∀ j, 2 ≤ j → j ≤ n → t < circuitConstant j := by
  have a : ∀ᶠ t in 𝓝 δ, isolatedPlanes n t := (open_set n).mem_nhds h
  have b : ∀ᶠ t in 𝓝 δ, 2 * n * t < Real.logb 2 n :=
    ((continuous_const.mul continuous_id).tendsto δ).eventually (gt_mem_nhds small)
  have c : ∀ᶠ t in 𝓝 δ, ∀ j ∈ Set.Icc 2 n, t < circuitConstant j :=
    (Set.finite_Icc 2 n).eventually_all.mpr fun j hj => gt_mem_nhds (circuits j hj.1 hj.2)
  obtain ⟨η,pos,sub⟩ := Metric.mem_nhds_iff.mp (a.and (b.and c))
  refine ⟨η,pos,fun t ht => ?_⟩
  have mem : t ∈ Metric.ball δ η := by
    rw [Metric.mem_ball, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2]
  obtain ⟨p,q,r⟩ := sub mem
  exact ⟨p,q,fun j lo hi => r j ⟨lo,hi⟩⟩

/-- The outstanding geometric alternative concerns *minimizers*.
The rank here is the rank after discarding all inactive indices. -/
def higherMinimum (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
    (k : ℕ) (v : Fin k → M) (U : Submodule ℝ E),
      Config n v U (rho n) ∧ 2 ≤ finrank ℝ (projectedSpan v U (support v U))

theorem Config.classify {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {v : Fin k → M} {U : Submodule ℝ E} (c : Config n v U (rho n))
    (record : ∀ j, 2 ≤ j → j < n → threshold n < threshold j) (low : ¬higherMinimum n) :
    k = n ∧ finrank ℝ U + 1 = k ∧ rho n = threshold n ∧
      WallConfiguration M (fun i => (v i : E)) U := by
  have rank := c.projected_rank
  have pos := c.support_rank.1
  have small : ¬ 2 ≤ finrank ℝ (projectedSpan v U (support v U)) :=
    fun h => low ⟨E,_,_,_,_,_,M,inferInstance,inferInstance,k,v,U,c,h⟩
  have one : finrank ℝ (projectedSpan v U (support v U)) = 1 := by omega
  obtain ⟨size,eq,rest⟩ := c.rigidity_of_rank_one record
    (upper_bounds (c.lower.trans_le c.upper) le_rfl).2.1 one
  exact ⟨eq,by omega,rest⟩

/-- At a strict record, the sole remaining geometric obstruction to
the conclusion is a minimizing configuration of projected rank ≥ 2.
The circuit gap is derived by testing the simplex itself. -/
theorem geometric_alternative (hn : 2 < n)
    (record : ∀ j, 2 ≤ j → j < n → threshold n < threshold j) :
    higherMinimum n ∨ (rho n = threshold n ∧
      ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ico (threshold n) (threshold n + η),
        isolatedPlanes n t ∧ 2 * n * t < Real.logb 2 n ∧
          ∀ j, 2 ≤ j → j ≤ n → t < circuitConstant j) := by
  by_cases high : higherMinimum n
  · exact Or.inl high
  have hn' : 1 < n := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := (rho_minimum hn').1
  have eq := (c.classify record high).2.2.1
  have isolated : isolatedPlanes n (rho n) := by
    rintro ⟨E,ag,ip,fd,ms,bs,M,d,l,k,v,U,W,a,b,bad⟩
    obtain ⟨e,hu,_⟩ := a.classify record high
    have hw := (b.classify record high).2.1
    rw [eq] at a b
    exact bad ⟨e,hw,unique_plane b a e hw hu⟩
  rw [eq] at isolated
  refine Or.inr ⟨eq,isolated.interval (threshold_lt hn') ?_⟩
  intro j hj jn
  have le := (upper_bounds hj jn).2.2
  rw [← eq]
  apply lt_of_le_of_ne le
  intro same
  let : NeZero j := ⟨by omega⟩
  have a := simplex_config hj jn
  rw [← same] at a
  obtain ⟨e,hr,_⟩ := a.classify record high
  rw [Simplex.line,finrank_span_singleton (Simplex.nonzero _)] at hr
  omega

/-- Uniform in the rank beyond the scalar record threshold. The
first branch still has to be ruled out for all sufficiently large n. -/
theorem geometric_alternative_eventually :
    ∀ᶠ n : ℕ in atTop, higherMinimum n ∨ (rho n = threshold n ∧
      ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ico (threshold n) (threshold n + η),
        isolatedPlanes n t ∧ 2 * n * t < Real.logb 2 n ∧
          ∀ j, 2 ≤ j → j ≤ n → t < circuitConstant j) := by
  obtain ⟨N,_,record⟩ := threshold_eventually
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 2] with n hn ht
  exact geometric_alternative ht (record n hn)

end Persistence.FirstLoss
