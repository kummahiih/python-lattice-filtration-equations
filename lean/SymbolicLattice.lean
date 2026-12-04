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

/-- Denominator-cleared separate concavity of an affine cut cost plus
    the projected regularizer. The integer interval endpoint argument
    and level-set decomposition are supplied in the chapter. -/
theorem cut_chord (h a b c r : Int) :
    h*(c+b*a-r*a*a) - ((h-a)*c+a*(c+b*h-r*h*h)) =
      r*h*a*(h-a) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : h*(b*a) = a*(b*h) := by ac_rfl
  have h2 : h*(r*a*a) = r*h*a*a := by ac_rfl
  have h3 : a*(r*h*h) = r*h*a*h := by ac_rfl
  omega

theorem cut_chord_nonnegative (h a b c r : Int)
    (ha : 0 ≤ a) (hah : a ≤ h) (hr : 0 ≤ r) :
    0 ≤ h*(c+b*a-r*a*a) - ((h-a)*c+a*(c+b*h-r*h*h)) := by
  rw [cut_chord]
  have hh : 0 ≤ h := by omega
  have hd : 0 ≤ h-a := by omega
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hr hh) ha) hd

end SymbolicLattice
