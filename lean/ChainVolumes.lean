import Std

/-! CLXIX and CLXX. Exact rational identities. Matrix and analytic
hypotheses behind the determinant factorizations remain external. -/
namespace ChainVolumes

/-- Prefix Gram determinants start at x, pass through the intermediate
values and end at z. The last determinant is allowed to be zero. -/
def changes (x : Rat) (z : Rat) : List Rat → List Rat
  | [] => [z / x]
  | y :: ys => (y / x) :: changes y z ys

theorem telescope (x z : Rat) (ys : List Rat)
    (hx : x ≠ 0) (hy : ∀ y ∈ ys, y ≠ 0) :
    (changes x z ys).prod * x = z := by
  induction ys generalizing x with
  | nil => simpa [changes] using (Rat.div_mul_cancel (a := z) hx)
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at hy
    rw [changes, List.prod_cons, Rat.mul_comm (y/x), Rat.mul_assoc,
        Rat.div_mul_cancel hx]
    exact ih y hy.1 hy.2

/-- The arithmetic content of the frames changes by u. Their primitive
Gram determinants change by v. The resulting ratio is u²v. -/
theorem content_change {x y s t u v : Rat} (h : x^2*s ≠ 0)
    (hc : y = u*x) (hg : t = v*s) :
    (y^2*t) / (x^2*s) = u^2*v := by
  have he : y^2*t = (u^2*v) * (x^2*s) := by grind
  rw [he, Rat.mul_div_cancel h]

/-- For a rational two-by-two matrix these are the traces of the first
two powers. No assumption of symmetry or diagonalizability is needed. -/
theorem two_traces (a b c d : Rat) :
    (a+d)^2 - (a*a + b*c + c*b + d*d) = 2 * (a*d-b*c) := by
  grind

theorem same_det {a b c d e f g h : Rat} (h₁ : a+d = e+h)
    (h₂ : a*a + b*c + c*b + d*d = e*e + f*g + g*f + h*h) :
    a*d-b*c = e*h-f*g := by
  have ha := two_traces a b c d
  have hb := two_traces e f g h
  rw [h₁, h₂] at ha
  grind

structure Factor where
  scalar : Rat
  original : Rat
  transported : Rat

theorem pow_mul (a b : Rat) (d : Nat) : (a*b)^d = a^d * b^d := by
  induction d with
  | zero => grind
  | succ d ih => grind

/-- Single Gram determinants have the form a^d times an operator
determinant. The comparison preserves each operator determinant. -/
theorem singles (d : Nat) (xs : List Factor)
    (matchDet : ∀ x ∈ xs, x.original = x.transported) :
    (xs.map (fun x => x.scalar^d * x.original)).prod =
      (xs.map Factor.scalar).prod^d * (xs.map Factor.transported).prod := by
  induction xs with
  | nil =>
    simp
    induction d with
    | zero => rfl
    | succ d ih => rw [Rat.pow_succ, ← ih, Rat.mul_one]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at matchDet
    simp only [List.map_cons, List.prod_cons, ih matchDet.2, matchDet.1, pow_mul]
    grind

/-- Cross-multiplied chain comparison for arbitrary dimension and length.
The chain Gram identity is an input. Division requires nonzero scalars. -/
theorem transfer (d : Nat) (xs : List Factor) (c volume : Rat)
    (matchDet : ∀ x ∈ xs, x.original = x.transported)
    (chain : volume = c^d * (xs.map Factor.transported).prod) :
    volume * (xs.map Factor.scalar).prod^d =
      c^d * (xs.map (fun x => x.scalar^d * x.original)).prod := by
  rw [chain, singles d xs matchDet]
  grind

end ChainVolumes
