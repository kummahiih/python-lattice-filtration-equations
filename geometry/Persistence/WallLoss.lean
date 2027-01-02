import Persistence.LeftDrop
import Persistence.DeformationFailure
import Persistence.ThresholdLoss
import Persistence.WordCount

/-! CCXXX Theorem 4.1. Identify the exact difference of the two
survival events before counting. The word and both internal flags
are the same on the two sides. -/
noncomputable section
namespace Persistence.Deformation
open Module Submodule FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule AmbientEvent Count flags)
variable {k p : ℕ} [Fact p.Prime]

def gap (p k : ℕ) := Real.logb 2 p - threshold k

def cubePass (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  Pair.passes (basis hk (le_refl (0:ℝ))) (gap p k) p

def wallPass (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  Pair.passes (basis hk (wall_pos hk).le) (gap p k) p

def extra (hk : 1 < k) (p : ℕ) [Fact p.Prime] :=
  exceptional (r:=![1,k]) (wallCoord hk p) (reducedPlane k p)

/-- The disjoint union is pointwise on the full internal histories. -/
theorem partition (hk : 1 < k) (cut : (k : ℝ) * threshold k < Real.logb 2 p)
    {w : List ℕ} (hw : Schedule [1,k] w) (L : ChainTuple p ![1,k]) :
    (cubePass hk p w L ↔ wallPass hk p w L ∨ extra hk p w L) ∧
    (wallPass hk p w L → extra hk p w L → False) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ wall k) := ⟨(wall_pos hk).le⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  have rank : (⊥ : Submodule ℝ (Ambient k)) < ⊤ := (plane_cheap hk).1.trans_le le_top
  obtain ⟨h,bound,eq⟩ := Pair.form hw
  let F := observe (prime p) (L 1)
  have no := extra_disjoint hk F (h:=h)
  unfold cubePass wallPass extra exceptional
  rw [Pair.at_left _ _ rank L eq,Pair.at_left _ _ rank L eq,eq]
  change ((Real.logb 2 p - gap p k <
    outgoing (preimageGrade (residualSpace (cubeCoord hk p) F h)) ⊥) ↔
    (Real.logb 2 p - gap p k <
    outgoing (preimageGrade (residualSpace (wallCoord hk p) F h)) ⊥) ∨
    (Pair.deletion k h = 1 :: 0 :: List.replicate (k-1) 1 ∧
      residualSpace (wallCoord hk p) F 1 = reducedPlane k p)) ∧
      (Real.logb 2 p - gap p k <
    outgoing (preimageGrade (residualSpace (wallCoord hk p) F h)) ⊥ →
    (Pair.deletion k h = 1 :: 0 :: List.replicate (k-1) 1 ∧
      residualSpace (wallCoord hk p) F 1 = reducedPlane k p) → False)
  simp only [gap,sub_sub_cancel,← not_le, cube_failure hk cut F h,
    wall_failure hk cut F h bound,Pair.first_left]
  tauto

theorem exact_loss (hk : 1 < k) (cut : (k : ℝ) * threshold k < Real.logb 2 p)
    {a b : ℕ} (cc : Count (AmbientEvent (prime p) (cubePass hk p)) a)
    (cd : Count (AmbientEvent (prime p) (wallPass hk p)) b) :
    (a : ℚ) / flags p (k+1) - (b : ℚ) / flags p (k+1) = loss p k := by
  have e := subtract_loss (r:=![1,k]) (wallCoord hk p) (reducedPlane k p) rfl hk
    (reduced_rank hk) (C:=cubePass hk p) (D:=wallPass hk p)
    (fun _ L hw h => (partition hk cut hw L).1.mpr (.inl h)) (by
      intro w L hw
      have h := partition hk cut hw L
      unfold extra at h
      tauto) cc cd
  change (a : ℚ) / flags p [1,k].sum - (b : ℚ) / flags p [1,k].sum = loss p k at e
  simpa only [List.sum_cons,List.sum_nil,add_zero,add_comm 1 k] using e

end Persistence.Deformation
