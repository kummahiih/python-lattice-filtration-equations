import Std

namespace WeightedKernel

/-- Cleared numerator and denominator for a composite. Each term has
the same two denominators. Equalities are in an integral coefficient model. -/
theorem clear_sum_products (pairs : List (Int × Int)) (d e : Int) :
    (pairs.map (fun p => (e*p.1)*(d*p.2))).sum =
      (e*d)*(pairs.map (fun p => p.1*p.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- A nonzero common scale preserves equality of the final evaluations. -/
theorem cancel_scale (d x y : Int) (hd : d ≠ 0) : d*x = d*y ↔ x = y := by
  constructor
  · intro h
    have hz : d*(x-y) = 0 := by grind
    have := (Int.mul_eq_zero.mp hz).resolve_left hd
    omega
  · rintro rfl
    rfl

end WeightedKernel
