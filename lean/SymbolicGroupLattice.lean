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

/-- Nonnegative integer magnitudes dominate their number of unit levels. -/
theorem square_ge_self (a : Int) (ha : 0 ≤ a) : 0 ≤ a*a-a := by
  by_cases hz : a = 0
  · simp [hz]
  · have h : 0 ≤ a-1 := by omega
    simpa only [Int.mul_sub, Int.mul_one] using Int.mul_nonneg ha h

/-- Two equal-sign magnitudes have m common levels and t excess levels.
    Common levels contribute 4; excess levels contribute 1. -/
theorem equal_sign_levels (m t : Int) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    m+m+m+m+t ≤ (m+m+t)*(m+m+t) := by
  have h1 := square_ge_self m hm
  have h2 := square_ge_self t ht
  have h3 := Int.mul_nonneg hm ht
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm t m]
  omega

/-- Opposite-sign common levels cancel, leaving t unit levels. -/
theorem opposite_sign_levels (t : Int) (ht : 0 ≤ t) : t ≤ t*t := by
  have h := square_ge_self t ht
  omega

/-- Counts of equal signs and single nonzero endpoints in a Cartesian
    block. Feasibility of the counts is needed for the interpretation,
    not for this algebraic identity. -/
theorem signed_block_energy (a b c d p q : Int) :
    4*(a*c+b*d)+(a+b)*(q-c-d)+(p-a-b)*(c+d) =
      q*(a+b)+p*(c+d)+2*((a-b)*(c-d)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_comm q a, Int.mul_comm q b]
  omega

def rowProducts (a : Int) : List Int → Int
  | [] => 0
  | b :: bs => a*b + rowProducts a bs

def crossProducts : List Int → List Int → Int
  | [], _ => 0
  | a :: as, bs => rowProducts a bs + crossProducts as bs

theorem rowProducts_factor (a : Int) (bs : List Int) :
    rowProducts a bs = a*bs.sum := by
  induction bs with
  | nil => simp [rowProducts]
  | cons b bs ih => simp [rowProducts, ih, Int.mul_add]

/-- The extra complete-graph cut capacity factors into the two total
    cardinalities, without enumerating any expanded generators. -/
theorem crossProducts_factor (as bs : List Int) :
    crossProducts as bs = as.sum*bs.sum := by
  induction as with
  | nil => simp [crossProducts]
  | cons a as ih => simp [crossProducts, rowProducts_factor, ih, Int.add_mul]

/-- Denominator-cleared projected capacity for one cross block. -/
theorem quotient_capacity (n p q w r : Int) :
    n*(p*q*w)+r*(p*q) = p*q*(n*w+r) := by
  rw [Int.mul_add]
  have h1 : n*(p*q*w) = p*q*(n*w) := by ac_rfl
  have h2 : r*(p*q) = p*q*r := by ac_rfl
  rw [h1, h2]

/-- Representative invariance for a primitive kernel-line projection,
    after clearing its component size denominator. Disjoint lines have
    independent shifts, so this applies to each component separately. -/
theorem projection_shift (n r B sx sy k : Int) :
    n*(B+r*k*sy)-r*(sx+k*n)*sy = n*B-r*sx*sy := by
  simp only [Int.mul_add, Int.add_mul]
  have h : n*(r*k*sy) = r*(k*n)*sy := by ac_rfl
  omega

end SymbolicGroupLattice
