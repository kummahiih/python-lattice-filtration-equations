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

end SymbolicGroupLattice
