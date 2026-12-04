import Std.Tactic

/-! Exact integer factorization of the full Cartesian pair sum.
No real geometry, determinant theorem, or Python execution is modeled. -/
namespace SymbolicGroupLattice

def count : List (Int × Int) → Int
  | [] => 0
  | _ :: xs => 1 + count xs

def firstSum : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1 + firstSum xs

def secondSum : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.2 + secondSum xs

def diagonal : List (Int × Int) → Int
  | [] => 0
  | x :: xs => x.1*x.2 + diagonal xs

def rowSum (a : Int × Int) : List (Int × Int) → Int
  | [] => 0
  | b :: bs => (a.1+b.1)*(a.2+b.2) + rowSum a bs

def pairSum : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | a :: as, bs => rowSum a bs + pairSum as bs

theorem row_factor (a : Int × Int) (bs : List (Int × Int)) :
    rowSum a bs = count bs*(a.1*a.2) + diagonal bs +
      a.1*secondSum bs + a.2*firstSum bs := by
  induction bs with
  | nil => simp [rowSum, count, diagonal, firstSum, secondSum]
  | cons b bs ih =>
    simp only [rowSum, count, diagonal, firstSum, secondSum, ih,
      Int.add_mul, Int.mul_add, Int.one_mul]
    rw [Int.mul_comm b.1 a.2]
    omega

/-- All pq pair-feature products reduce to two diagonal moments and
two cross products of sums, for arbitrary finite integer lists. -/
theorem cartesian_pair_factor (as bs : List (Int × Int)) :
    pairSum as bs = count bs*diagonal as + count as*diagonal bs +
      firstSum as*secondSum bs + secondSum as*firstSum bs := by
  induction as with
  | nil => simp [pairSum, count, diagonal, firstSum, secondSum]
  | cons a as ih =>
    simp only [pairSum, row_factor, ih, count, diagonal, firstSum,
      secondSum, Int.add_mul, Int.mul_add, Int.one_mul]
    omega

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
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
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

end SymbolicGroupLattice
