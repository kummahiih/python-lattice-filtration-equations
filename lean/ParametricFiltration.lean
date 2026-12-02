import Std.Tactic

/-! Integer, denominator-cleared identities for the parametric families.
The real/rational metric and semistable extension theorem are separate
mathematical arguments in doc/parametric-families.md. -/

namespace ParametricFiltration

/-- Twice the mixed pivot is less than twice the projected pivot
exactly beyond the threshold. Positivity assumptions specify the domain. -/
theorem mixed_threshold (a t : Int) (_ha : 0 < a)
    (_ht : 0 ≤ t) (_hlt : t < a) :
    4 * (a - t) < a + t ↔ 3 * a < 5 * t := by
  omega

theorem mixed_wall (a t : Int) (_ha : 0 < a)
    (_ht : 0 ≤ t) (_hlt : t < a) :
    4 * (a - t) = a + t ↔ 3 * a = 5 * t := by
  omega

theorem mixed_positive (a t : Int) (ha : 0 < a)
    (ht : 0 ≤ t) (hlt : t < a) :
    0 < 2 * (a - t) ∧ 0 < a + t := by
  omega

/-- Write adapted entries as p,u,v,q,w,r. Undoing B=(sum,e2,e3)
produces the indicated original coordinate diagonal and cross terms.
Their sum is p, for all entries, not only the baseline example. -/
theorem collective_cancellation (p u v q w r : Int) :
    ((p - 2*u - 2*v + q + 2*w + r) + q + r) +
      (2*(u-q-w) + 2*(v-w-r) + 2*w) = p := by
  omega

/-- Coordinate rotation on one A2 component. -/
def rotate (v : Int × Int) : Int × Int := (-v.2, v.1 + v.2)

/-- The integer coordinate identity J^2 - J + I = 0.
The real eigenline argument using its negative discriminant is in the
documentation, not a formal real vector-space theorem here. -/
theorem rotation_relation (v : Int × Int) :
    rotate (rotate v) = ((rotate v).1 - v.1, (rotate v).2 - v.2) := by
  apply Prod.ext <;> simp [rotate] <;> omega

/-- Adding and subtracting the unnormalized swap projections recovers
twice the respective component coordinates. -/
theorem swap_split (u v : Int × Int) :
    ((u.1+v.1)+(u.1-v.1), (u.2+v.2)+(u.2-v.2)) =
        (2*u.1,2*u.2) ∧
    ((u.1+v.1)-(u.1-v.1), (u.2+v.2)-(u.2-v.2)) =
        (2*v.1,2*v.2) := by
  constructor <;> apply Prod.ext <;> omega

/-- At least two of the three nonnegative quadratic values contribute
at least m. The geometric norm identity is checked separately. -/
theorem three_norm_lower_bound (m p q s : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h : (m ≤ p ∧ m ≤ q) ∨ (m ≤ p ∧ m ≤ s) ∨
      (m ≤ q ∧ m ≤ s)) : 2*m ≤ p+q+s := by
  omega

/-- Denominator-cleared Schur cancellation for any entry of the
binary tail in a rank-six collective tensor family. Division by p
in the rational Gram calculation requires p > 0 separately. -/
theorem binary_tail_schur (p b x y : Int) :
    p * (b + p*x*y) - (p*x)*(p*y) = p*b := by
  have h : p * (p*x*y) = (p*x)*(p*y) := by ac_rfl
  rw [Int.mul_add, h]
  omega

end ParametricFiltration
