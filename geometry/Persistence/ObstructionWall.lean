import Persistence.WallLoss
import Persistence.PairAmbient
import Persistence.AmbientTests

/-! CCXXX §4.1 on actual lattices and walks. -/
noncomputable section
namespace Persistence.Deformation
open Module Adaptation FiniteIncidence LatticeFiltration
open PrimeFlags (Count flags)
open Split (Walk multiple)

variable {k p : ℕ} [Fact p.Prime]

theorem zero_frame (k : ℕ) : Orthonormal ℝ (@v k 0) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [dot le_rfl,scale]

/-- Same exact vertices, widths and means, with prescribed normalized
grades. In particular at zero the right shape has an orthonormal basis. -/
def Realizes (p k : ℕ) (t : ℝ) (M : Submodule ℤ (Pair.Ambient k))
    [DiscreteTopology M] [IsZLattice ℝ M] :=
  ∃ (z : Profile M 2) (e : Ambient k ≃ₗᵢ[ℝ] (z.piece 1)),
    z.F = Pair.flag k ∧ z.Exact ∧ z.width 0 = 1 ∧ z.width 1 = k ∧
    z.mean 0 = 0 ∧ z.mean 1 = gap p k ∧
    z.normalized 0 = Cubic.cube _ ∧ z.normalized 1 = Pair.image e (lattice k t)

/-- The probability loss uses the full count of walks in each lattice. -/
def Obstruction (p k : ℕ) :=
  ∃ (C : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology C) (_ : IsZLattice ℝ C)
    (D : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology D) (_ : IsZLattice ℝ D)
    (a b f : ℕ),
    Realizes p k 0 C ∧ Realizes p k (wall k) D ∧
    Count (Walk C p (multiple p C)) f ∧ Count (Walk D p (multiple p D)) f ∧ 0 < f ∧
    Count (Profile.survivors C p) a ∧ Count (Profile.survivors D p) b ∧
    (a : ℚ) / f - (b : ℚ) / f = loss p k ∧ (b : ℚ) / f < (a : ℚ) / f

theorem obstruction (hk : 1 < k) (cut : (k : ℝ) * threshold k < Real.logb 2 p) :
    Obstruction p k := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ wall k) := ⟨(wall_pos hk).le⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  have pos : 0 < gap p k := sub_pos.mpr (lt_trans
    (lt_mul_of_one_lt_left (threshold_pos hk) (by exact_mod_cast hk)) cut)
  obtain ⟨C,c₁,c₂,x,e,cF,cE,cL,cR,cl,cr,cu,cv,c⟩ :=
    Pair.ambient (basis hk (le_refl (0:ℝ))) (normalized hk le_rfl zero_le_one)
      (by omega) pos
  obtain ⟨D,d₁,d₂,y,g,dF,dE,dL,dR,dl,dr,du,dv,d⟩ :=
    Pair.ambient (basis hk (wall_pos hk).le) (normalized hk (wall_pos hk).le (wall_le_one hk))
      (by omega) pos
  have cc := Packing.count_words (prime p) (cubePass hk p)
  have cd := Packing.count_words (prime p) (wallPass hk p)
  have diff := exact_loss hk cut cc cd
  refine ⟨C,c₁,c₂,D,d₁,d₂,_,_,flags p (k+1),⟨x,e,cF,cE,cL,cR,cl,cr,cu,cv⟩,
    ⟨y,g,dF,dE,dL,dR,dl,dr,du,dv⟩,?_,?_,PrimeFlags.flags_positive (prime p) _,
    (c p _).mpr cc,(d p _).mpr cd,diff,sub_pos.mp (diff.symm ▸ loss_pos (p:=p) hk)⟩
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks C p
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks D p

/-- At seven the loss occurs strictly below every candidate circuit
threshold, even under the proposed prime restriction. -/
theorem seven (p : ℕ) [Fact p.Prime] :
    Obstruction p 7 ∧ threshold 7 < circuitConstant 2 ∧
    (∀ i, 2 ≤ i → i ≤ 7 → circuitConstant 2 ≤ circuitConstant i) ∧
    7 * circuitConstant 2 < Real.logb 2 p := by
  obtain ⟨_,lt,h⟩ := seven_cutoffs (Fact.out : p.Prime)
  exact ⟨obstruction (by decide) (by simpa using lt), seven_strict,
    fun _ hi hl => circuit_seven hi hl,h⟩

end Persistence.Deformation
