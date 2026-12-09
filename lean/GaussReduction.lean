import Std.Tactic

/-! Arithmetic core of exact binary Gauss reduction.
Coordinates are integral in the supplied reduced basis. The correspondence
between Python's loop and these lemmas is not itself formalized. -/

namespace GaussReduction

def norm (a b c x y : Int) : Int :=
  a * (x*x) + (2*b) * (x*y) + c * (y*y)

private theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hn hn

private theorem square_at_least_one (x : Int) (h : x ≠ 0) : 1 ≤ x*x := by
  by_cases hp : 0 < x
  · have hm := Int.mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ x by omega)
    rw [Int.sub_mul, Int.one_mul] at hm
    omega
  · have hn : 0 < -x := by omega
    have hm := Int.mul_nonneg (show 0 ≤ -x-1 by omega) (show 0 ≤ -x by omega)
    rw [Int.sub_mul, Int.one_mul] at hm
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    omega

/-- Reduced Gram entries imply twice the norm dominates the diagonal
lower bound. The sign of the mixed product is handled explicitly. -/
theorem reduced_norm_bound (a b c x y : Int)
    (ha : 0 < a) (hc : a ≤ c) (hb₁ : -a ≤ 2*b) (hb₂ : 2*b ≤ a) :
    a * (x*x+y*y) ≤ 2 * norm a b c x y := by
  have hy := square_nonnegative y
  have hd := Int.mul_nonneg (show 0 ≤ c-a by omega) hy
  rw [Int.sub_mul] at hd
  by_cases hxy : 0 ≤ x*y
  · have hs := Int.mul_nonneg (show 0 ≤ a by omega) (square_nonnegative (x-y))
    have ht := Int.mul_nonneg (show 0 ≤ a+2*b by omega) hxy
    have he : 2 * norm a b c x y - a*(x*x+y*y) =
        a*((x-y)*(x-y)) + 2*((a+2*b)*(x*y)) + 2*((c-a)*(y*y)) := by
      unfold norm
      grind
    have hd' : 0 ≤ (c-a)*(y*y) := Int.mul_nonneg (by omega) hy
    omega
  · have hs := Int.mul_nonneg (show 0 ≤ a by omega) (square_nonnegative (x+y))
    have ht := Int.mul_nonneg (show 0 ≤ a-2*b by omega) (show 0 ≤ -(x*y) by omega)
    have he : 2 * norm a b c x y - a*(x*x+y*y) =
        a*((x+y)*(x+y)) + 2*((a-2*b)*(-(x*y))) + 2*((c-a)*(y*y)) := by
      unfold norm
      grind
    have hd' : 0 ≤ (c-a)*(y*y) := Int.mul_nonneg (by omega) hy
    omega

/-- Every nonzero integral vector in a reduced binary chart has
squared norm at least that of the first basis vector. -/
theorem reduced_shortest (a b c x y : Int)
    (ha : 0 < a) (hc : a ≤ c) (hb₁ : -a ≤ 2*b) (hb₂ : 2*b ≤ a)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    a ≤ norm a b c x y := by
  by_cases hx : x = 0
  · subst x
    have hy := square_at_least_one y (by omega)
    have hm := Int.mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ y*y-1 by omega)
    rw [Int.mul_sub, Int.mul_one] at hm
    simp [norm]
    omega
  · by_cases hy : y = 0
    · subst y
      have h := square_at_least_one x hx
      have hm := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ x*x-1 by omega)
      rw [Int.mul_sub, Int.mul_one] at hm
      simp [norm]
      omega
    · have hxx := square_at_least_one x hx
      have hyy := square_at_least_one y hy
      have hm := Int.mul_nonneg (show 0 ≤ a by omega)
        (show 0 ≤ x*x+y*y-2 by omega)
      rw [Int.mul_sub] at hm
      have he : a*2 = 2*a := Int.mul_comm _ _
      rw [he] at hm
      have hl := reduced_norm_bound a b c x y ha hc hb₁ hb₂
      omega

/-- A shear v ↦ v-q*u preserves the Gram determinant. -/
theorem shear_det (a b c q : Int) :
    a*(c-2*q*b+q*q*a)-(b-q*a)*(b-q*a) = a*c-b*b := by
  grind

/-- The norm in the new chart agrees with the old norm after applying
the corresponding integral coefficient transformation. -/
theorem shear_norm (a b c q x y : Int) :
    norm a (b-q*a) (c-2*q*b+q*q*a) x y =
      norm a b c (x-q*y) y := by
  unfold norm
  grind

theorem swap_norm (a b c x y : Int) :
    norm c b a x y = norm a b c y x := by
  unfold norm
  grind

/-- If the old mixed entry is outside the reduced interval and the new
entry is inside, the squared second norm strictly decreases. -/
theorem shear_decreases (a b c q : Int) (ha : 0 < a)
    (outside : 2*b < -a ∨ a < 2*b)
    (lower : -a ≤ 2*(b-q*a)) (upper : 2*(b-q*a) ≤ a) :
    c-2*q*b+q*q*a < c := by
  let d := b-q*a
  have hd₁ : -a ≤ 2*d := lower
  have hd₂ : 2*d ≤ a := upper
  have hs : d*d < b*b := by
    rcases outside with h | h
    · have hp := Int.mul_pos (show 0 < d-b by omega) (show 0 < -b-d by omega)
      have he : (d-b)*(-b-d) = b*b-d*d := by grind
      omega
    · have hp := Int.mul_pos (show 0 < b-d by omega) (show 0 < b+d by omega)
      have he : (b-d)*(b+d) = b*b-d*d := by grind
      omega
  have he : a*(c-2*q*b+q*q*a)-d*d = a*c-b*b := shear_det a b c q
  by_cases h : c-2*q*b+q*q*a < c
  · exact h
  · have hm := Int.mul_nonneg (show 0 ≤ a by omega)
        (show 0 ≤ (c-2*q*b+q*q*a)-c by omega)
    rw [Int.mul_sub] at hm
    omega

/-- The lexicographic descent can be encoded by a single integer score:
twice the sum of squared lengths, plus one if a swap is necessary. -/
def score (a c : Int) : Int := 2*(a+c) + if c<a then 1 else 0

theorem swap_decreases (a c : Int) (h : c < a) :
    score c a < score a c := by
  have hn : ¬ a < c := by omega
  simp [score, h, hn] <;> omega

theorem shorter_second_decreases (a c d : Int) (h : d < c) :
    score a d < score a c := by
  unfold score
  split <;> split <;> omega

/-- The Euclidean quotient used in Python's floor formula has a
remainder in [0,2a); that remainder gives the reduced interval. -/
theorem rounding_interval (a b q r : Int)
    (h : 2*b+a = (2*a)*q+r)
    (hr : 0 ≤ r) (hu : r < 2*a) :
    -a ≤ 2*(b-q*a) ∧ 2*(b-q*a) < a := by
  have he : 2*(b-q*a) = r-a := by
    grind
  omega

/-- A nonzero second coefficient gives the standard determinant bound.
Together with reduced_shortest this excludes any other destabilizing line. -/
theorem independent_norm_bound (a b c x y : Int)
    (hD : 0 < a*c-b*b) (hy : y ≠ 0) :
    a*c-b*b ≤ a*norm a b c x y := by
  have hsq := square_at_least_one y hy
  have hm := Int.mul_nonneg (show 0 ≤ a*c-b*b by omega)
    (show 0 ≤ y*y-1 by omega)
  rw [Int.mul_sub, Int.mul_one] at hm
  have hs := square_nonnegative (a*x+b*y)
  have he : a*norm a b c x y =
      (a*x+b*y)*(a*x+b*y)+(a*c-b*b)*(y*y) := by
    unfold norm
    grind
  omega

theorem independent_not_destabilizing (a b c x y : Int)
    (ha : 0 < a) (hc : a ≤ c) (hb₁ : -a ≤ 2*b) (hb₂ : 2*b ≤ a)
    (hD : 0 < a*c-b*b) (hy : y ≠ 0) :
    a*c-b*b ≤ norm a b c x y * norm a b c x y := by
  have hl := reduced_shortest a b c x y ha hc hb₁ hb₂ (Or.inr hy)
  have hd := independent_norm_bound a b c x y hD hy
  have hm := Int.mul_nonneg (show 0 ≤ norm a b c x y-a by omega)
    (show 0 ≤ norm a b c x y by omega)
  rw [Int.sub_mul] at hm
  omega

/-- Swap and shear are invertible integral coordinate transformations. -/
theorem shear_inverse (q x y : Int) :
    (x-q*y)+q*y = x := by omega

theorem swap_basis_det (u₁ u₂ v₁ v₂ : Int) :
    v₁*u₂-v₂*u₁ = -(u₁*v₂-u₂*v₁) := by grind

theorem shear_basis_det (u₁ u₂ v₁ v₂ q : Int) :
    u₁*(v₂-q*u₂)-u₂*(v₁-q*u₁) = u₁*v₂-u₂*v₁ := by grind

theorem score_nonnegative (a c : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ score a c := by
  unfold score
  split <;> omega

/-- A strictly descending run with nonnegative integer scores has
at most its starting score many transitions. -/
def Descending : Int → List Int → Prop
  | _, [] => True
  | s, t :: ts => 0 ≤ t ∧ t < s ∧ Descending t ts

theorem descent_bound (s : Int) (ts : List Int) (hs : 0 ≤ s)
    (h : Descending s ts) : (ts.length : Int) ≤ s := by
  induction ts generalizing s with
  | nil => simpa using hs
  | cons t ts ih =>
    change 0 ≤ t ∧ t < s ∧ Descending t ts at h
    have ht := ih t h.1 h.2.2
    simp only [List.length_cons]
    omega

end GaussReduction
