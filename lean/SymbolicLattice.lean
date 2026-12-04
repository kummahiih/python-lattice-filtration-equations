import Std.Tactic

namespace SymbolicLattice

/-- Two-dimensional constant-value operator determinant, over integers.
    The rational specialization and invariant-subspace argument are separate. -/
theorem constant_det (p q r m : Int) :
    (r+q*m)*(r+p*m)-(q*m)*(p*m)=r*(r+(p+q)*m) := by
  have h : (r+q*m)*(r+p*m) =
      r*r + r*(p*m) + r*(q*m) + (q*m)*(p*m) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h' : (q*m)*r = r*(q*m) := by ac_rfl
    rw [h']
    omega
  rw [h, Int.mul_add, Int.add_mul, Int.mul_add]
  omega

end SymbolicLattice
