import Persistence.Deformation
import Persistence.CubicEndpoint
import Persistence.BoundaryFlags

/-!
CCXXX §4.1. On a common finite-field flag compare the actual modified
first slopes with the wall allowance. The extra event occurs precisely
at the first drop to the reduction of the sum-zero hyperplane.
-/
noncomputable section
namespace Persistence.Deformation
open Submodule Module Adaptation FiniteIncidence LatticeFiltration AdaptiveFlags
open scoped TensorProduct

variable {k p : ℕ} [Fact p.Prime]

def reducedPlane (k p : ℕ) :=
  (inside (lattice k (wall k)) (plane k (wall k))).baseChange (ZMod p)

theorem reduced_rank (hk : 1 < k) :
    finrank (ZMod p) (reducedPlane k p) = k - 1 := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ wall k) := ⟨(wall_pos hk).le⟩
  exact (reduction_rank (plane_full hk (wall_pos hk).le) (Fact.out : p.Prime)).trans
    (plane_rank hk (wall_pos hk).le)

def wallCoord (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  ((basis hk (wall_pos hk).le).baseChange (ZMod p)).equivFun

def cubeCoord (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  ((basis hk (le_refl (0:ℝ))).baseChange (ZMod p)).equivFun

private theorem residue_axis {t : ℝ} (hk : 1 < k) (ht : 0 ≤ t) (F : Flag (Fin p) k) (h : ℕ)
    (i : Fin k) :
    v t i ∈ preimageGrade (residualSpace ((basis hk ht).baseChange (ZMod p)).equivFun F h) ↔
      F.val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ t) := ⟨ht⟩
  let W := residualSpace ((basis hk ht).baseChange (ZMod p)).equivFun F h
  have hp := (Fact.out : p.Prime)
  rw [← basis_apply hk ht i,← (preimage_between hp W).residual,preimage_residual hp,
    residual_mem,Cubic.code_axis]

/-- At the wall the cubic test still sees precisely the coordinate
vectors. This does not require the stricter small-budget test of §6. -/
theorem cube_failure (hk : 1 < k) (cut : (k : ℝ) * threshold k < Real.logb 2 p)
    (F : Flag (Fin p) k) (h : ℕ) :
    outgoing (preimageGrade (residualSpace (cubeCoord hk p) F h)) ⊥ ≤ threshold k ↔
      ∃ i, F.val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  have orth : Orthonormal ℝ (@v k 0) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp [dot le_rfl,scale]
  let W := residualSpace (cubeCoord hk p) F h
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp W
  have rank : (⊥ : Submodule ℝ (Ambient k)) < ⊤ := (plane_cheap hk).1.trans_le le_top
  constructor
  · intro test
    obtain ⟨U,hu,nz,bound,inc⟩ :=
      (cheap_witness (normalized hk le_rfl zero_le_one) d hp rank
        (threshold_pos hk).le (by rwa [finrank_euclideanSpace_fin])).mp test
    obtain ⟨i,hi⟩ := cube_cheap (M := lattice k 0) hk finrank_euclideanSpace_fin rfl orth hu nz bound
    exact ⟨i,(residue_axis hk le_rfl F h i).mp (inc ⟨subset_span (Set.mem_range_self _),hi⟩)⟩
  rintro ⟨i,hi⟩
  have := discrete_sub d.upper
  have := d.lattice
  have mem : v 0 i ∈ preimageGrade W := (residue_axis hk le_rfl F h i).mpr hi
  refine (vector_bound mem (orth.ne_zero i)).trans ?_
  rw [orth.1,Real.logb_one]
  exact (threshold_pos hk).le

private theorem plane_inclusion (hk : 1 < k)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] lattice k (wall k))) :
    reducedPlane k p ≤ W ↔ ∀ i j, v (wall k) i - v (wall k) j ∈ preimageGrade W := by
  let : Fact (1 < k) := ⟨hk⟩
  have ht := (wall_pos hk).le
  let : Fact (0 ≤ wall k) := ⟨ht⟩
  have hp := (Fact.out : p.Prime)
  have inc := (preimage_between hp W).reduce_section (U := plane k (wall k))
  rw [preimage_residual hp] at inc
  rw [reducedPlane,inc]
  constructor
  · intro sub i j
    by_cases h : i = j
    · simp [h]
    exact sub (diff_mem ht j ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩)
  intro all
  let j : Fin k := ⟨0,by omega⟩
  rw [← sect_plane ht j]
  exact span_le.mpr (Set.range_subset_iff.mpr (fun i => all i.val j))

theorem extra_disjoint (hk : 1 < k) (F : Flag (Fin p) k) {h : ℕ}
    (extra : h = 1 ∧ residualSpace (wallCoord hk p) F 1 = reducedPlane k p) :
    ¬ ∃ i, F.val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  have ht := (wall_pos hk).le
  let : Fact (0 ≤ wall k) := ⟨ht⟩
  obtain ⟨rfl,e⟩ := extra
  let W := residualSpace (wallCoord hk p) F 1
  let N := preimageGrade W
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp W
  rintro ⟨i,hi⟩
  have mem : v (wall k) i ∈ N := (residue_axis hk ht F 1 i).mpr hi
  have all := (plane_inclusion hk W).mp e.ge
  have same : lattice k (wall k) = N := by
    refine le_antisymm (span_le.mpr ?_) d.upper
    rintro _ ⟨j,rfl⟩
    simpa using N.add_mem (all j i) mem
  have top : W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y,rfl⟩ := reduce_surjective p x
    have test := d.residual y
    rw [preimage_residual hp] at test
    exact test.mpr (same.le y.property)
  have rank := residual_rank (wallCoord hk p) F (show 1 ≤ k by omega)
  change finrank (ZMod p) W = k - 1 at rank
  rw [top,finrank_top,(wallCoord hk p).finrank_eq,finrank_pi,Fintype.card_fin] at rank
  omega

theorem wall_failure (hk : 1 < k) (cut : (k : ℝ) * threshold k < Real.logb 2 p)
    (F : Flag (Fin p) k) (h : ℕ) (bound : h ≤ k) :
    outgoing (preimageGrade (residualSpace (wallCoord hk p) F h)) ⊥ ≤ threshold k ↔
      (∃ i, F.val h (AdaptiveFlags.axis i)) ∨
      (h = 1 ∧ residualSpace (wallCoord hk p) F 1 = reducedPlane k p) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ wall k) := ⟨(wall_pos hk).le⟩
  have hp := (Fact.out : p.Prime)
  let W := residualSpace (wallCoord hk p) F h
  have test : (∃ i, v (wall k) i ∈ preimageGrade W) ↔ ∃ i, F.val h (AdaptiveFlags.axis i) :=
    exists_congr (residue_axis hk (wall_pos hk).le F h)
  rw [endpoint hk hp cut (preimage_between hp W),test,← plane_inclusion hk W]
  constructor
  · rintro (hit|incl)
    · exact Or.inl hit
    have rank := finrank_mono incl
    have dim : finrank (ZMod p) W = k - h := residual_rank (wallCoord hk p) F bound
    rw [reduced_rank hk,dim] at rank
    by_cases zero : h = 0
    · left
      let i : Fin k := ⟨0,by omega⟩
      subst h
      refine ⟨i,?_⟩
      rw [← Cubic.code_axis (basis hk (wall_pos hk).le) i p,← residual_mem,residual_zero]
      exact trivial
    have one : h = 1 := by omega
    right
    refine ⟨one,?_⟩
    rw [← one]
    exact (eq_of_le_of_finrank_eq incl (by rw [reduced_rank hk,dim,one])).symm
  rintro (hit|⟨rfl,eq⟩)
  · exact Or.inl hit
  exact Or.inr eq.ge

end Persistence.Deformation
