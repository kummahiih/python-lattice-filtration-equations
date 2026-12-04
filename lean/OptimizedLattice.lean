import FactoredLattice
import Std.Tactic

/-! E: arithmetic controls for the signs and pivot products of an
orthogonal coordinate quotient. The geometry is not formalized. -/
namespace OptimizedLattice

open FactoredLattice

theorem bridge_first_cross_numerator (d : Int) :
    projectedNumerator d 0 1 1 = -1 := bridge_cross_negative d

/-- After clearing the earlier pivot, the next correction changes sign
because one cross pairing is negative. -/
theorem bridge_next_cross_numerator (d : Int) :
    projectedNumerator d 0 (-1) 1 = 1 := by simp [projectedNumerator]

theorem signed_cancellation_cleared (d entry : Int) :
    projectedNumerator d entry (dotPairs [(1, 1), (1, -1)]) 1 = d * entry := by
  rw [same_support_different_cross.1]
  simp [projectedNumerator]

theorem eliminated_bridge_det_positive (k : Int) (hk : k > 1) :
    projectedNumerator k k 1 1 > 0 := by
  have hp : (k - 1) * (k + 1) > 0 := Int.mul_pos (by omega) (by omega)
  simp [Int.sub_mul, Int.mul_add] at hp
  simp [projectedNumerator]
  omega

end OptimizedLattice
