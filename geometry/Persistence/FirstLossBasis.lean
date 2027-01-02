import Persistence.FirstLossCharts
import Persistence.CompactFrames

/-!
CCXXX §8 and CCXXIX §8.3. A finite collection of integral charts with
bounded columns gives a uniform bound for an integral basis. Conversely,
given a bound on such a basis in a normalized lattice, the integral
coordinates of every vector below a prescribed length belong to a
common finite set. The basis bound here uses the independent short
vectors supplied by a first-loss configuration.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Finset

/-- Choose one integral basis per chart. Each of its real coordinate
expansions supplies a bound valid for every realization of that chart. -/
theorem finite_chart_basis {k : ℕ} {S : Set (Submodule ℤ (ChartSpace k))}
    (fin : S.Finite) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ∈ S,
      ∀ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (M : Submodule ℤ F) (_ : DiscreteTopology M)
        (_ : IsZLattice ℝ M) (A : ChartSpace k ≃ₗ[ℝ] F),
        (∀ x, x ∈ L ↔ A x ∈ M) → (∀ j, ‖A (axes k j)‖ ≤ R) →
        ∃ b : Basis (Fin k) ℤ M, ∀ i, ‖(b i : F)‖ ≤ C := by
  let T := {L : Submodule ℤ (ChartSpace k) | L ∈ S ∧ Nonempty (Basis (Fin k) ℤ L)}
  have : Finite T := (fin.subset (show T ⊆ S from fun _ h => h.1)).to_subtype
  let b := fun L : T => Classical.choice L.property.2
  let size := fun z : T × Fin k =>
    ∑ j, ‖(axes k).repr (b z.1 z.2 : ChartSpace k) j‖ * R
  obtain ⟨C,hC⟩ := (Set.finite_range size).bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro L hL F ag ip fd M ds lt A h len
  have inv (x : F) : x ∈ M ↔ A.symm x ∈ L := by rw [h,A.apply_symm_apply]
  have := transport_discrete A.symm inv
  have := transport_lattice A.symm inv
  let l : T := ⟨L,hL,⟨finBasisOfFinrankEq ℤ L
    ((ZLattice.rank ℝ L).trans finrank_euclideanSpace_fin)⟩⟩
  refine ⟨(b l).map (transport_integral A h),fun i => ?_⟩
  rw [Basis.map_apply]
  let x := (b l i : ChartSpace k)
  change ‖A x‖ ≤ _
  refine le_trans ?_ ((hC (Set.mem_range_self (l,i))).trans (le_max_left _ _))
  conv_lhs => rw [← (axes k).sum_repr x,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (len j) (norm_nonneg _)

/-- Uniformly bounded integral bases for all first-loss configurations
at a fixed rank and price cutoff, independently of the ambient space. -/
theorem bounded_basis (k : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (_ : MeasurableSpace F) (_ : BorelSpace F)
        (M : Submodule ℤ F) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (n : ℕ) (v : Fin k → M) (U : Submodule ℝ F) (δ : ℝ), Config n v U δ → δ ≤ B →
        ∃ b : Basis (Fin k) ℤ M, ∀ i, ‖(b i : F)‖ ≤ C := by
  obtain ⟨C,pos,basis⟩ := finite_chart_basis (finite_overgroups (span ℤ (Set.range (axes k)))
    (Nat.factorial_pos ⌊((2 : ℝ)^B)^k⌋₊)) (2 ^ B)
  refine ⟨C,pos,?_⟩
  intro F ag ip fd ms bs M ds lt n v U δ c le
  let e := ((stdOrthonormalBasis ℝ F).reindex (finCongr c.rank)).repr
  have h := Pair.maps_image e M
  have := h.discrete
  obtain ⟨L,A,mem,eq,vectors⟩ := (c.isometry h).pullback le (axes k)
  refine basis L mem F ag ip fd M ds lt (A.trans e.symm.toLinearEquiv) ?_ ?_
  · intro x
    exact (eq x).trans (h.symm (A x)).symm
  intro i
  change ‖e.symm (A (axes k i))‖ ≤ _
  rw [e.symm.norm_map,vectors]
  change ‖e (v i)‖ ≤ _
  rw [e.norm_map]
  exact (c.length i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)

/-- At fixed rank, one finite set contains the integral coordinates of
all vectors of length at most T for *every* normalized lattice with a
basis bounded by R, in any such basis. -/
theorem finite_coordinates (k : ℕ) {R : ℝ} (pos : 0 ≤ R) (T : ℝ) :
    ∃ S : Set (Fin k → ℤ), S.Finite ∧
      ∀ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (_ : MeasurableSpace F) (_ : BorelSpace F)
        (M : Submodule ℤ F) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (b : Basis (Fin k) ℤ M), Normalized M → (∀ i, ‖(b i : F)‖ ≤ R) →
        ∀ x : M, ‖(x : F)‖ ≤ T → (fun i => b.repr x i) ∈ S := by
  obtain ⟨C,hC,bound⟩ := inverse_bound (axes k) R pos
  let D := ⌈C * T⌉
  refine ⟨_,Set.Finite.pi' (t := fun _ : Fin k => Set.Icc (-D) D)
    (fun _ => Set.finite_Icc _ _),?_⟩
  intro F ag ip fd ms bs M ds lt b norm len x hx
  let u := b.ofZLatticeBasis ℝ M
  have rank : finrank ℝ F = k := by rw [finrank_eq_card_basis u,Fintype.card_fin]
  let e := ((stdOrthonormalBasis ℝ F).reindex (finCongr rank)).repr
  let A := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).trans u.equivFun.symm
  let G := (A.trans e.toLinearEquiv).toLinearMap.toContinuousLinearMap
  have col (i) : G (axes k i) = e (u i) := by
    change e (u.equivFun.symm (axes k i).ofLp) = _
    congr 1
    apply u.equivFun.symm_apply_eq.mpr
    funext j
    rw [Basis.equivFun_self,axes,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    simp [eq_comm]
  have frame : G ∈ frames (axes k) R := by
    constructor
    · intro i
      rw [col,e.norm_map,Basis.ofZLatticeBasis_apply]
      exact len i
    have eq : Matrix.gram ℝ (fun i => G (axes k i)) = Matrix.gram ℝ u := by
      ext i j
      rw [Matrix.gram_apply,Matrix.gram_apply,col,col,e.inner_map_map]
    rw [eq]
    have mem (i) : u i ∈ M := by rw [Basis.ofZLatticeBasis_apply]; exact (b i).property
    exact (one_le_pow₀ (norm.vol_ge_one full_top)).trans
      (gram_lattice full_top u.linearIndependent u.span_eq mem).1
  let y := A.symm (x : F)
  have y_le : ‖y‖ ≤ C * T := by
    have le : ‖y‖ ≤ C * ‖e (A (A.symm (x : F)))‖ := bound G frame y
    rw [A.apply_symm_apply,e.norm_map] at le
    exact le.trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hC))
  intro i
  have eq : y i = (b.repr x i : ℝ) := b.ofZLatticeBasis_repr_apply ℝ M x i
  have le : |(b.repr x i : ℝ)| ≤ D := by
    rw [← eq,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans (y_le.trans (Int.le_ceil _))
  exact abs_le.mp (by exact_mod_cast le)

/-- The basis bound and finite coordinate list apply simultaneously.
The list covers the designated vectors and any other vector below the
same length cutoff. -/
theorem bounded_basis_coordinates (k : ℕ) (B : ℝ) :
    ∃ (C : ℝ) (S : Set (Fin k → ℤ)), 0 ≤ C ∧ S.Finite ∧
      ∀ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (_ : MeasurableSpace F) (_ : BorelSpace F)
        (M : Submodule ℤ F) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (n : ℕ) (v : Fin k → M) (U : Submodule ℝ F) (δ : ℝ), Config n v U δ → δ ≤ B →
        ∃ b : Basis (Fin k) ℤ M, (∀ i, ‖(b i : F)‖ ≤ C) ∧
          (∀ i, (fun j => b.repr (v i) j) ∈ S) ∧
          ∀ x : M, ‖(x : F)‖ ≤ 2 ^ B → (fun j => b.repr x j) ∈ S := by
  obtain ⟨C,pos,basis⟩ := bounded_basis k B
  obtain ⟨S,fin,coord⟩ := finite_coordinates k pos (2 ^ B)
  refine ⟨C,S,pos,fin,?_⟩
  intro F ag ip fd ms bs M ds lt n v U δ c le
  obtain ⟨b,bd⟩ := basis F ag ip fd ms bs M ds lt n v U δ c le
  have covers := coord F ag ip fd ms bs M ds lt b c.normal bd
  exact ⟨b,bd,fun i => covers _ ((c.length i).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)),covers⟩

end Persistence.FirstLoss
