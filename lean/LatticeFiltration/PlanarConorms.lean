import LatticeFiltration.PlanarBisectors
import LatticeFiltration.PlanarMoments

/-! CCXVIII. Evaluate the signed polygon, then recover the sorted conorms.
All coordinates below are numerators with common denominator 2D.
The identities tolerate a repeated vertex at a rectangular degeneration.
The chapter identifies the cycle geometrically and requires D positive. -/
namespace LatticeFiltration.PlanarConorms

open GuardedTransport (signedArea)
open LatticeFiltration.PlanarMoments

def disc (p q r : Int) := p*q + p*r + q*r
def form (p q r : Int) : Gram := ⟨p+r, -r, q+r⟩

def X (p q r : Int) : Point := ((q+r)*p, -(p+r)*q)
def Y (p q r : Int) : Point := (2*disc p q r - (q+r)*p, (p+r)*q)
def Z (p q r : Int) : Point := ((q+r)*p, 2*disc p q r - (p+r)*q)

/-- Numerators for 4D times squared radius and 12D times mean error. -/
def worst (p q r : Int) := (p+r)*(q+r)*(p+q)
def average (p q r : Int) := (p+q+r)*disc p q r + p*q*r

theorem determinant (p q r : Int) :
    (p+r)*(q+r) - r*r = disc p q r := by unfold disc; grind

/-- Membership of the represented point x / (2D), defined using all
competitors in the lattice, without division or an enumeration bound. -/
def nearest (p q r : Int) (x : Point) :=
  ∀ m n : Int, sq (form p q r) x ≤
    sq (form p q r) (x.1 - 2*disc p q r*m, x.2 - 2*disc p q r*n)

private theorem nearest_of_corner {p q r : Int} {x : Point}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : 0 < disc p q r)
    (hc : PlanarBisectors.Corner (2*disc p q r*(p+r)) (2*disc p q r*(-r))
      (2*disc p q r*(q+r)) (2*((p+r)*x.1+(-r)*x.2)) (2*((-r)*x.1+(q+r)*x.2))) :
    nearest p q r x ∧ nearest p q r (opposite x) := by
  let d := 2*disc p q r
  have h₁ : 0 ≤ p+r+ -r := by omega
  have h₂ : 0 ≤ q+r+ -r := by omega
  have h₃ : -r ≤ 0 := by omega
  have h₄ : 0 < d := by unfold d; omega
  have hp' : 0 ≤ d*(p+r)+d*(-r) := by
    rw [← Int.mul_add]
    exact Int.mul_nonneg (by omega) h₁
  have hq' : 0 ≤ d*(q+r)+d*(-r) := by
    rw [← Int.mul_add]
    exact Int.mul_nonneg (by omega) h₂
  have hr' : d*(-r) ≤ 0 := by
    rw [Int.mul_neg]
    exact Int.neg_nonpos_of_nonneg (Int.mul_nonneg (by omega) hr)
  have f := PlanarBisectors.corner_feasible hp' hq' hr' hc
  constructor
  · exact (PlanarBisectors.nearest_iff h₁ h₂ h₃ x.1 x.2 d h₄).mpr f
  · apply (PlanarBisectors.nearest_iff h₁ h₂ h₃ (-x.1) (-x.2) d h₄).mpr
    rw [show 2*((p+r)* -x.1 + -r* -x.2) = -(2*((p+r)*x.1 + -r*x.2)) by grind,
        show 2*(-r* -x.1 + (q+r)* -x.2) = -(2*(-r*x.1 + (q+r)*x.2)) by grind]
    exact PlanarBisectors.antipodal.mpr f

/-- Connect the three actual vertex numerators and their negatives
to every integer distance comparison in the original quadratic form. -/
theorem vertices_nearest {p q r : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : 0 < disc p q r) :
    ∀ x ∈ [X p q r, Y p q r, Z p q r], nearest p q r x ∧ nearest p q r (opposite x) := by
  intro x hx
  apply nearest_of_corner hp hq hr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · left
    simp only [X, disc]
    constructor <;> grind
  · right; left
    simp only [Y, disc]
    constructor <;> grind
  · right; right; left
    simp only [Z, disc]
    constructor <;> grind

/-- All three pairs of endpoints lie on the same ellipse. -/
theorem corners (p q r : Int) :
    let g := form p q r
    let h := disc p q r * worst p q r
    sq g (X p q r) = h ∧ sq g (Y p q r) = h ∧ sq g (Z p q r) = h := by
  simp only [sq, GaussReduction.norm, form, X, Y, Z, disc, worst]
  constructor
  · grind
  constructor <;> grind

theorem wedges (p q r : Int) :
    let t := 2*disc p q r
    signedArea (X p q r) (Y p q r) = t*((p+r)*q) ∧
    signedArea (Y p q r) (Z p q r) = t*((p+q)*r) ∧
    signedArea (Z p q r) (opposite (X p q r)) = t*((q+r)*p) := by
  simp only [signedArea, opposite, X, Y, Z, disc]
  constructor
  · grind
  constructor <;> grind

def total (E : Point → Point → Int) (p q r : Int) :=
  let x := X p q r
  let y := Y p q r
  let z := Z p q r
  polygon E x [y,z,opposite x,opposite y,opposite z]

theorem area (p q r : Int) :
    total signedArea p q r = 2*(2*disc p q r)^2 := by
  obtain ⟨a,b,c⟩ := wedges p q r
  unfold total
  dsimp only
  rw [hexagon_area, a, b, c]
  unfold disc
  grind

/-- For equal endpoint norms h, the edge sum uses just the norm of
their sum (the facet vector in these coordinates). -/
private theorem edge_value (g : Gram) (x y : Point) (h : Int)
    (hx : sq g x = h) (hy : sq g y = h) :
    2 * edge g x y =
      signedArea x y * (2*h + sq g (x.1+y.1, x.2+y.2)) := by
  have e : sq g (x.1+y.1, x.2+y.2) = sq g x + 2*pair g x y + sq g y := by
    simp only [sq, GaussReduction.norm, pair]
    grind
  rw [e, edge, hx, hy]
  grind

private theorem fan_sum (p q r : Int) :
    let t := 2*disc p q r
    let h := disc p q r * worst p q r
    t*((p+r)*q) * (2*h + t^2*(p+r)) +
    t*((p+q)*r) * (2*h + t^2*(p+q)) +
    t*((q+r)*p) * (2*h + t^2*(q+r)) =
      16*(disc p q r)^3 * average p q r := by
  dsimp only
  unfold disc worst average
  unfold disc
  grind

/-- The actual closed polygon sum, with 12 and the fourth power of
the vertex denominator cleared. -/
theorem moment (p q r : Int) :
    total (edge (form p q r)) p q r = 16*(disc p q r)^3 * average p q r := by
  let g := form p q r
  let x := X p q r
  let y := Y p q r
  let z := Z p q r
  let t := 2*disc p q r
  have e₁ : sq g (x.1+y.1, x.2+y.2) = t^2*(p+r) := by
    simp only [sq, GaussReduction.norm, g, form, x, X, y, Y, t]
    grind
  have e₂ : sq g (y.1+z.1, y.2+z.2) = t^2*(p+q) := by
    simp only [sq, GaussReduction.norm, g, form, y, Y, z, Z, t]
    grind
  have e₃ : sq g (z.1+(opposite x).1, z.2+(opposite x).2) = t^2*(q+r) := by
    simp only [sq, GaussReduction.norm, g, form, z, Z, x, X, opposite, t]
    grind
  have neg : sq g (opposite x) = sq g x := by
    simp only [sq, GaussReduction.norm, opposite]
    grind
  obtain ⟨a,b,c⟩ := wedges p q r
  obtain ⟨hx,hy,hz⟩ := corners p q r
  change polygon (edge g) x [y,z,opposite x,opposite y,opposite z] = _
  rw [hexagon_moment, Int.mul_add, Int.mul_add, edge_value g x y _ hx hy,
      edge_value g y z _ hy hz, edge_value g z (opposite x) _ hz (neg.trans hx),
      e₁, e₂, e₃]
  exact (by rw [show signedArea x y = _ from a, show signedArea y z = _ from b,
                show signedArea z (opposite x) = _ from c]
            exact fan_sum p q r)

/-- Twice D times the monic recovery cubic, evaluated at an arbitrary integer. -/
def cubic (D W M x : Int) := 2*D*x^3 - (M+W)*x^2 + 2*D*D*x - D*(M-W)

theorem factor (p q r x : Int) :
    cubic (disc p q r) (worst p q r) (average p q r) x =
      2*disc p q r*(x-p)*(x-q)*(x-r) := by
  unfold cubic average worst disc
  grind

private theorem extremes {p q r x : Int} (hd : 0 < disc p q r)
    (lo : r ≤ p) (hi : p ≤ q)
    (h : cubic (disc p q r) (worst p q r) (average p q r) x = 0) :
    r ≤ x ∧ x ≤ q := by
  rw [factor] at h
  simp only [Int.mul_eq_zero] at h
  omega

private theorem sum_identity (p q r : Int) :
    worst p q r + average p q r = 2*disc p q r*(p+q+r) := by
  unfold worst average disc
  grind

/-- In a reduced chart the conorms are ordered r ≤ p ≤ q. Two extremal
roots and the sum determine all three, even at multiple roots. -/
theorem recover {p q r u v w : Int}
    (hd : 0 < disc p q r) (lo : r ≤ p) (hi : p ≤ q) (lo' : w ≤ u) (hi' : u ≤ v)
    (d : disc p q r = disc u v w) (a : worst p q r = worst u v w)
    (b : average p q r = average u v w) :
    p = u ∧ q = v ∧ r = w := by
  have roots (x : Int) :
      cubic (disc p q r) (worst p q r) (average p q r) x =
      cubic (disc u v w) (worst u v w) (average u v w) x := by rw [d,a,b]
  have hd' : 0 < disc u v w := d ▸ hd
  have e₁ := extremes (x := v) hd lo hi (by rw [roots, factor]; simp)
  have e₂ := extremes (x := w) hd lo hi (by rw [roots, factor]; simp)
  have e₃ := extremes (x := q) hd' lo' hi' (by rw [← roots, factor]; simp)
  have e₄ := extremes (x := r) hd' lo' hi' (by rw [← roots, factor]; simp)
  have s : 2*disc u v w*(p+q+r) = 2*disc u v w*(u+v+w) := by
    have h := sum_identity p q r
    rw [d,a,b,sum_identity] at h
    exact h.symm
  have h := Int.eq_of_mul_eq_mul_left (by omega : 2*disc u v w ≠ 0) s
  omega

/-- Determinant and covering radius alone can miss a strict line. -/
theorem same_radius :
    disc 38 39 7 = disc 17 53 16 ∧ worst 38 39 7 = worst 17 53 16 ∧
    average 38 39 7 ≠ average 17 53 16 ∧
    (38+7)^2 ≥ disc 38 39 7 ∧ (17+16)^2 < disc 17 53 16 := by decide

end LatticeFiltration.PlanarConorms
