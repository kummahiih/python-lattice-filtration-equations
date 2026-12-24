import LatticeFiltration.LayerCrossing

/-!
CCXIX. Common refinements of a planar Voronoi cell with a translate.
The two tests on a proposed overlap are exact arithmetic. The integral
is represented by the formal polynomial primitives of CCXVIII.
-/

namespace LatticeFiltration.AttachmentMoments

open PlanarMoments
open PlanarConorms (disc form)
open PlanarBisectors (Six Band)
open GuardedTransport (signedArea)

variable {p q r d : Int} {u : Point}

/-- Membership of x/d expressed in the three bands of CCXVIII. -/
def cell (g : Gram) (d : Int) (x : Point) :=
  Six (d*g.a) (d*g.b) (d*g.c) (2*(g.a*x.1+g.b*x.2)) (2*(g.b*x.1+g.c*x.2))

theorem cell_iff (g : Gram) (hd : 0 < d) (hp : 0 ≤ g.a+g.b)
    (hq : 0 ≤ g.c+g.b) (hr : g.b ≤ 0) (x : Point) :
    cell g d x ↔ ∀ m n : Int, sq g x ≤ sq g (x.1-d*m,x.2-d*n) :=
  (PlanarBisectors.nearest_iff hp hq hr x.1 x.2 d hd).symm

/-- For center u/d an overlap exists exactly when u/(2d) belongs
to the base cell. Doubling the denominator includes the midpoint
even for a point contact at odd coordinates. -/
theorem touch_iff (g : Gram) (d : Int) (u : Point) :
    (∃ x, cell g (2*d) x ∧ cell g (2*d) (diff x (dilate 2 u))) ↔
      cell g (2*d) u := by
  constructor
  · rintro ⟨x,h,h'⟩
    have e (a b s t i j : Int) :
        2*(a*(s-2*i)+b*(t-2*j)) = 2*(a*s+b*t)-2*(2*(a*i+b*j)) := by grind
    simp only [cell, diff, dilate, e] at h'
    unfold cell at h ⊢
    unfold Six Band at *
    omega
  · intro h
    refine ⟨u,h,?_⟩
    rw [show diff u (dilate 2 u) = opposite u by
      simp only [diff, dilate, opposite, Prod.mk.injEq]; omega]
    simp only [cell, opposite, Int.mul_neg, ← Int.neg_add]
    exact PlanarBisectors.antipodal.mpr h

private theorem combine {a b s t i j : Int}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : Band a s) (ht : Band b t) :
    Band (i*a+j*b) (i*s+j*t) := by
  have l := Int.mul_le_mul_of_nonneg_left hs.1 hi
  have l' := Int.mul_le_mul_of_nonneg_left ht.1 hj
  rw [Int.mul_neg] at l l'
  have := Int.mul_le_mul_of_nonneg_left hs.2 hi
  have := Int.mul_le_mul_of_nonneg_left ht.2 hj
  unfold Band
  omega

/-- Sharp coordinate bounds for the doubled cell. Invert the Gram
matrix using the first and third bands, then the second and third. -/
theorem bounds (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : cell (form p q r) (2*d) u) :
    Band (d*(disc p q r+r*q)) (disc p q r*u.1) ∧
    Band (d*(disc p q r+r*p)) (disc p q r*u.2) := by
  have x := combine hq hr h.1 h.2.2
  have y := combine hp hr h.2.1 h.2.2
  simp only [form] at x y
  have recast {a b s t : Int} (h : Band a b) (e : a = 2*s) (e' : b = 2*t) :
      Band s t := by
    unfold Band at *
    omega
  constructor
  · apply recast x <;> unfold disc <;> grind
  · apply recast y <;> unfold disc <;> grind

private theorem strict_bound {D s x : Int} (hd : 0 < d) (hs : s < D)
    (hD : 0 < D) (h : Band (d*(D+s)) (D*x)) :
    -2*d < x ∧ x < 2*d := by
  have := Int.mul_pos hd (show 0 < D-s by omega)
  have e : d*(D-s) = D*(2*d)-d*(D+s) := by grind
  have e' : D*(-2*d) = -(D*(2*d)) := by grind
  unfold Band at h
  constructor
  · by_cases lo : x ≤ -2*d
    · have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hD)
      omega
    omega
  · by_cases hi : 2*d ≤ x
    · have := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hD)
      omega
    omega

/-- In a reduced chart each component of the translate index lies
between −2 and 1 if the attachment is reduced modulo the unit square. -/
theorem index_box (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (hd : 0 < d)
    (t n : Point) (tx : 0 ≤ t.1 ∧ t.1 < d) (ty : 0 ≤ t.2 ∧ t.2 < d)
    (h : cell (form p q r) (2*d) (along t n d)) :
    (-2 ≤ n.1 ∧ n.1 ≤ 1) ∧ (-2 ≤ n.2 ∧ n.2 ≤ 1) := by
  have pq := Int.mul_pos hp hq
  have pr := Int.mul_nonneg (Int.le_of_lt hp) hr
  have qr := Int.mul_nonneg (Int.le_of_lt hq) hr
  have hD : 0 < disc p q r := by unfold disc; omega
  obtain ⟨x,y⟩ := bounds (Int.le_of_lt hp) (Int.le_of_lt hq) hr h
  have box (v i : Int) (hv : 0 ≤ v ∧ v < d) (h : -2*d < v+d*i ∧ v+d*i < 2*d) :
      -2 ≤ i ∧ i ≤ 1 := by
    by_cases lo : i ≤ -3
    · have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hd)
      omega
    by_cases hi : 2 ≤ i
    · have := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hd)
      omega
    omega
  exact ⟨box _ _ tx (strict_bound hd (by unfold disc; rw [Int.mul_comm r q]; omega) hD x),
    box _ _ ty (strict_bound hd (by unfold disc; rw [Int.mul_comm r p]; omega) hD y)⟩

/-! ## Integrating the squared affine difference -/

structure Affine where
  a : Int
  b : Int
  c : Int

def Affine.eval (f : Affine) (x : Point) := f.a*x.1 + f.b*x.2 + f.c

def gap (g : Gram) (u : Point) : Affine :=
  ⟨2*(g.a*u.1+g.b*u.2), 2*(g.b*u.1+g.c*u.2), -sq g u⟩

theorem difference (g : Gram) (u x : Point) :
    sq g x - sq g (diff x u) = (gap g u).eval x := by
  simp only [gap, Affine.eval, sq, GaussReduction.norm, diff]
  grind

/-- Send each vertex to the value axis. The Jacobian below still
comes from the original triangle, even when f is constant. -/
def image (f : Affine) (x : Point) : Point := (f.eval x,0)

def axis : Gram := ⟨1,0,0⟩

def bary (o x y : Point) (s t : Int) :=
  along (along o (diff x o) s) (diff y o) t

theorem interpolate (f : Affine) (o x y : Point) (s t : Int) :
    sq axis (bary (image f o) (image f x) (image f y) s t) =
      (f.eval (bary o x y s t))^2 := by
  have e : bary (image f o) (image f x) (image f y) s t = image f (bary o x y s t) := by
    simp only [bary, along, diff, image, Affine.eval, Prod.mk.injEq]
    constructor <;> grind
  rw [e]
  simp [image, sq, axis, GaussReduction.norm, Int.pow_succ]

theorem inner_step (f : Affine) (o x y : Point) (s t : Int) :
    (inner axis (image f o) (image f x) (image f y) s).deriv t =
      3 * (f.eval (bary o x y s t))^2 := by
  rw [inner_derivative, ← interpolate]
  rfl

def triangle (f : Affine) (o x y : Point) :=
  let poly := outer axis (image f o) (image f x) (image f y)
  area2 o x y * (poly.eval 1 - poly.eval 0)

def quadratic (a b c : Int) := a^2+b^2+c^2+a*b+b*c+c*a

/-- Apply the endpoint evaluation on the value axis, retaining
twelve times the oriented integral. -/
theorem triangle_formula (f : Affine) (o x y : Point) :
    triangle f o x y = area2 o x y * quadratic (f.eval o) (f.eval x) (f.eval y) := by
  simp only [triangle, outer, Primitive.eval, axis, image, sq, pair, GaussReduction.norm,
    quadratic]
  grind

/-- Three equally weighted midpoints integrate the square. The factor
two converts each midpoint evaluation to the sum of endpoint values. -/
theorem midpoints (f : Affine) (o x y : Point) :
    2 * triangle f o x y = area2 o x y *
      ((f.eval o+f.eval x)^2+(f.eval x+f.eval y)^2+(f.eval y+f.eval o)^2) := by
  rw [triangle_formula]
  unfold quadratic
  grind

def cone (f : Affine) (x y : Point) :=
  signedArea x y * quadratic f.c (f.eval x) (f.eval y)

/-- The boundary rule unlocks all CCXVIII subdivision theorems,
including the arbitrary finite triangulation with a directed-edge
permutation witness. -/
theorem rule (f : Affine) : Boundary (triangle f) (cone f) where
  reverse x y := by unfold cone quadratic signedArea; grind
  formula o x y := by
    rw [triangle_formula, area_boundary]
    simp only [cone, quadratic, Affine.eval, signedArea]
    grind

theorem collinear (f : Affine) (x y z : Point) (h : area2 x y z = 0) :
    cone f x z = cone f x y + cone f y z :=
  (rule f).insert x y z (by rw [triangle_formula, h, Int.zero_mul])

theorem transport (g : Gram) (u v t x : Point) (xs : List Point) :
    polygon (cone (gap g (linear u v t))) (linear u v x) (xs.map (linear u v)) =
      signedArea u v * polygon (cone (gap (pull g u v) t)) x xs := by
  have e (y : Point) : (gap g (linear u v t)).eval (linear u v y) =
      (gap (pull g u v) t).eval y := by
    rw [← difference, ← difference, show diff (linear u v y) (linear u v t) =
        linear u v (diff y t) by
          simp only [diff, linear, Prod.mk.injEq]; constructor <;> grind,
      sq_linear, sq_linear]
  apply polygon_map
  intro a b
  rw [cone, area_linear, e, e, cone, Int.mul_assoc]
  simp only [gap, sq_linear]

/-- Metric clearing contributes m². Clearing vertex and translation
coordinates contributes d² for area and d⁴ for the squared gap. -/
theorem scaling (g : Gram) (m d : Int) (t x : Point) (xs : List Point) :
    polygon (cone (gap (rescale m g) (dilate d t))) (dilate d x) (xs.map (dilate d)) =
      m^2*d^6 * polygon (cone (gap g t)) x xs := by
  have c : (gap (rescale m g) (dilate d t)).c = m*d^2*(gap g t).c := by
    simp only [gap, rescale, sq, dilate, GaussReduction.norm]
    grind
  have e (y : Point) : (gap (rescale m g) (dilate d t)).eval (dilate d y) =
      m*d^2*(gap g t).eval y := by
    simp only [Affine.eval, c]
    simp only [gap, rescale, dilate]
    grind
  apply polygon_map
  intro a b
  rw [cone, c, e, e, cone, show signedArea (dilate d a) (dilate d b) =
    d^2 * signedArea a b by simp only [signedArea, dilate]; grind]
  unfold quadratic
  grind

private theorem square_nonneg (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · rw [show x^2 = x*x by grind]
    exact Int.mul_nonneg h h
  · rw [show x^2 = (-x)*(-x) by grind]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem nonnegative (a b c : Int) :
    0 ≤ quadratic a b c ∧ (quadratic a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) := by
  have ha := square_nonneg a
  have hb := square_nonneg b
  have hc := square_nonneg c
  have hs := square_nonneg (a+b+c)
  have e : 2*quadratic a b c = a^2+b^2+c^2+(a+b+c)^2 := by unfold quadratic; grind
  refine ⟨by omega, ?_⟩
  have vanish (x : Int) (h : x^2 = 0) : x = 0 := by
    rw [show x^2 = x*x by grind, Int.mul_eq_zero] at h
    omega
  constructor
  · intro _
    exact ⟨vanish _ (by omega), vanish _ (by omega), vanish _ (by omega)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    decide

private theorem gradient_zero (f : Affine) (o x y : Point) (area : 0 < area2 o x y)
    (ho : f.eval o = 0) (hx : f.eval x = 0) (hy : f.eval y = 0) :
    f.a = 0 ∧ f.b = 0 := by
  have e : area2 o x y * f.a =
      (f.eval x-f.eval o)*(y.2-o.2)-(f.eval y-f.eval o)*(x.2-o.2) := by
    simp only [area2, signedArea, diff, Affine.eval]
    grind
  have e' : area2 o x y * f.b =
      (f.eval y-f.eval o)*(x.1-o.1)-(f.eval x-f.eval o)*(y.1-o.1) := by
    simp only [area2, signedArea, diff, Affine.eval]
    grind
  simp only [ho, hx, hy, Int.sub_zero, Int.zero_mul, Int.mul_eq_zero] at e e'
  omega

/-- On a positive-area triangle a nonsingular metric forces strict
gain for every nonzero displacement of the two centers. -/
theorem rigidity (g : Gram) (det : g.a*g.c-g.b*g.b ≠ 0) (u o x y : Point)
    (area : 0 < area2 o x y) :
    0 ≤ triangle (gap g u) o x y ∧
    (triangle (gap g u) o x y = 0 ↔ u = (0,0)) := by
  let f := gap g u
  obtain ⟨hn,hz⟩ := nonnegative (f.eval o) (f.eval x) (f.eval y)
  rw [triangle_formula]
  refine ⟨Int.mul_nonneg (Int.le_of_lt area) hn, ?_⟩
  constructor
  · intro h
    obtain ⟨ho,hx,hy⟩ := hz.mp ((Int.mul_eq_zero.mp h).resolve_left (by omega))
    obtain ⟨a,b⟩ := gradient_zero f o x y area ho hx hy
    have e : 2*(g.a*g.c-g.b*g.b)*u.1 = g.c*f.a-g.b*f.b := by
      simp only [f, gap]; grind
    have e' : 2*(g.a*g.c-g.b*g.b)*u.2 = g.a*f.b-g.b*f.a := by
      simp only [f, gap]; grind
    simp only [a,b,Int.mul_zero,Int.sub_zero,Int.mul_eq_zero] at e e'
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · rintro rfl
    simp [gap, Affine.eval, sq, GaussReduction.norm, quadratic]

/-! ## The vertex maximum -/

def combinePoints (m n : Int) (x y : Point) : Point :=
  (m*x.1+n*y.1, m*x.2+n*y.2)

variable {m n : Int} {x y z : Point}

private theorem mix_sq (g : Gram) (h : dilate (m+n) z = combinePoints m n x y) :
    (m+n)^2 * sq g z =
      (m+n)*(m*sq g x+n*sq g y) - m*n*sq g (diff x y) := by
  have e : (m+n)^2 * sq g z = sq g (dilate (m+n) z) := by
    simp only [dilate, sq, GaussReduction.norm]
    grind
  rw [e, h]
  simp only [sq, GaussReduction.norm, combinePoints, diff]
  grind

private theorem mix_affine (f : Affine) (h : dilate (m+n) z = combinePoints m n x y) :
    (m+n)^2 * (f.eval z)^2 =
      (m+n)*(m*(f.eval x)^2+n*(f.eval y)^2) - m*n*(f.eval x-f.eval y)^2 := by
  have e : (m+n)*f.eval z = m*f.eval x+n*f.eval y := by
    simp only [dilate, combinePoints, Prod.mk.injEq] at h
    obtain ⟨hx,hy⟩ := h
    unfold Affine.eval
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm _ f.a, Int.mul_left_comm _ f.b, hx, hy]
    grind
  rw [show (m+n)^2 * (f.eval z)^2 = ((m+n)*f.eval z)^2 by grind, e]
  grind

def value (g : Gram) (u : Point) (H : Int) (x : Point) :=
  LayerCrossing.peak H (sq g x) (sq g (diff x u))

/-- The gap to the chord equals the sum of two nonnegative terms.
Here x, y and the point z on their segment use one common clearing. -/
theorem chord (g : Gram) (u : Point) (H : Int)
    (h : dilate (m+n) z = combinePoints m n x y) :
    (m+n)^2 * value g u H z = (m+n)*(m*value g u H x+n*value g u H y) -
      m*n*(4*H*sq g (diff x y)+((gap g u).eval x-(gap g u).eval y)^2) := by
  have h' : dilate (m+n) (diff z u) = combinePoints m n (diff x u) (diff y u) := by
    simp only [dilate, combinePoints, Prod.mk.injEq, diff] at h ⊢
    obtain ⟨hx,hy⟩ := h
    rw [Int.mul_sub, Int.mul_sub (m+n) z.2, hx, hy]
    constructor <;> grind
  have e := mix_sq g h'
  rw [show diff (diff x u) (diff y u) = diff x y by
    simp only [diff, Prod.mk.injEq]; omega] at e
  simp only [value, LayerCrossing.peak, difference]
  rw [Int.mul_add, Int.mul_add, Int.mul_left_comm _ (2*H),
    Int.mul_add ((m+n)^2) (sq g z), mix_sq g h, e, mix_affine (gap g u) h]
  grind

theorem segment_bound (g : Gram) (u : Point) {H R : Int} (hH : 0 ≤ H)
    (nonneg : 0 ≤ sq g (diff x y)) (hm : 0 ≤ m) (hn : 0 ≤ n) (hs : 0 < m+n)
    (h : dilate (m+n) z = combinePoints m n x y)
    (hx : value g u H x ≤ R) (hy : value g u H y ≤ R) :
    value g u H z ≤ R := by
  have a := Int.mul_le_mul_of_nonneg_left hx hm
  have b := Int.mul_le_mul_of_nonneg_left hy hn
  have t := Int.mul_le_mul_of_nonneg_left (Int.add_le_add a b) (Int.le_of_lt hs)
  have e : (m+n)*(m*R+n*R) = (m+n)^2*R := by grind
  have q := Int.mul_nonneg (Int.mul_nonneg hm hn)
    (Int.add_nonneg (Int.mul_nonneg (show 0 ≤ 4*H by omega) nonneg)
      (square_nonneg ((gap g u).eval x-(gap g u).eval y)))
  have pos : 0 < (m+n)^2 := by
    rw [show (m+n)^2 = (m+n)*(m+n) by grind]
    exact Int.mul_pos hs hs
  apply Int.le_of_mul_le_mul_left _ pos
  rw [chord g u H h]
  omega

/-! ## The triangular example

Use denominator 3 for horizontal points and centers. The three
two-dimensional pieces are parallelograms. Retain the three point
contacts in the support test, with no contribution to integrals.
-/

namespace Triangular

def G : Gram := form 1 1 1

theorem centers (n : Point) :
    cell G 6 (along (1,2) n 3) ↔
      n = (0,0) ∨ n = (0,-1) ∨ n = (-1,-1) ∨
      n = (1,0) ∨ n = (-1,0) ∨ n = (-1,-2) := by
  rcases n with ⟨i,j⟩
  simp only [cell,G,form,along,Six,Band,Prod.mk.injEq]
  omega

def patch (d : Int) (x u : Point) :=
  cell G (3*d) x ∧ cell G (3*d) (diff x (dilate d u))

/-- The extra clearing d permits a rational point anywhere in the
base hexagon. Each pair of inequalities describes a parallelogram. -/
theorem overlaps (hd : 0 < d) (x : Point) :
    let a := 2*x.1-x.2
    let b := 2*x.2-x.1
    let c := x.1+x.2
    (patch d x (1,2) ↔ 0 ≤ b ∧ b ≤ 3*d ∧ 0 ≤ c ∧ c ≤ 3*d) ∧
    (patch d x (1,-1) ↔ 0 ≤ a ∧ a ≤ 3*d ∧ -3*d ≤ b ∧ b ≤ 0) ∧
    (patch d x (-2,-1) ↔ -3*d ≤ a ∧ a ≤ 0 ∧ -3*d ≤ c ∧ c ≤ 0) ∧
    (patch d x (4,2) ↔ x = (2*d,d)) ∧
    (patch d x (-2,2) ↔ x = (-d,d)) ∧
    (patch d x (-2,-4) ↔ x = (-d,-2*d)) := by
  rcases x with ⟨i,j⟩
  simp only [patch,cell,G,form,Six,Band,diff,dilate,Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem covers (hd : 0 < d) (x : Point) :
    cell G (3*d) x ↔ patch d x (1,2) ∨ patch d x (1,-1) ∨ patch d x (-2,-1) := by
  obtain ⟨a,b,c,_⟩ := overlaps hd x
  rw [a,b,c]
  simp only [cell,G,form,Six,Band]
  omega

/-- Twice coordinate area at scale 3, and twelve times each square
integral at clearing 3⁶. Each cycle starts at the origin. -/
def piece (E : Point → Point → Point → Int) :=
  [polygon (E (1,2)) (0,0) [(2,1),(1,2),(-1,1)],
   polygon (E (1,-1)) (0,0) [(-1,-2),(1,-1),(2,1)],
   polygon (E (-2,-1)) (0,0) [(-1,1),(-2,-1),(-1,-2)]]

theorem evaluate :
    piece (fun _ => signedArea) = [6,6,6] ∧
    piece (fun u => cone (gap G u)) = [216,216,216] := by decide

/-- With common denominator 12·6⁴·9, the correction denominator
12·3⁶·4H is the same. The planar moment uses the full hexagon. -/
theorem mean :
    let base := PlanarConorms.total (edge G) 1 1 1
    let mass := 12*(6:Int)^4*9
    let product := 9*base+4*6^4*9
    18*product = 11*mass ∧
      216*(product-(piece (fun u => cone (gap G u))).sum) = 131*mass := by
  rw [evaluate.2]
  unfold G
  rw [PlanarConorms.moment]
  decide

/-- The point with horizontal coordinates (2/3,1/3) at physical
height one has squared distance 5/3. Compare every integer triple
after multiplying squared distances by nine. -/
theorem witness (i j k : Int) :
    15 ≤ sq G (2-k-3*i, 1-2*k-3*j) + 9*(1-2*k)^2 := by
  have check (x : Point) (h : cell G 3 x) :=
    (cell_iff G (d := 3) (by decide) (by decide) (by decide) (by decide) x).mp h i j
  by_cases k₀ : k = 0
  · subst k
    have := check (2,1) (by unfold cell Six Band; decide)
    change 6 ≤ sq G (2-3*i,1-3*j) at this
    simp
    omega
  by_cases k₁ : k = 1
  · subst k
    have := check (1,-1) (by unfold cell Six Band; decide)
    change 6 ≤ sq G (1-3*i,-1-3*j) at this
    rw [show (2:Int)-1 = 1 by decide, show (1:Int)-2*1 = -1 by decide]
    omega
  have nonneg (x y : Int) : 0 ≤ sq G (x,y) := by
    have e : sq G (x,y) = x^2+y^2+(x-y)^2 := by
      simp only [sq,G,form,GaussReduction.norm]
      grind
    have := square_nonneg x
    have := square_nonneg y
    have := square_nonneg (x-y)
    omega
  have away : 0 ≤ ((1-2*k)-3)*((1-2*k)+3) := by
    by_cases h : k < 0
    · exact Int.mul_nonneg (by omega) (by omega)
    rw [show ((1-2*k)-3)*((1-2*k)+3) = (2*k-1+3)*(2*k-1-3) by grind]
    exact Int.mul_nonneg (by omega) (by omega)
  have := nonneg (2-k-3*i) (1-2*k-3*j)
  have e : ((1-2*k)-3)*((1-2*k)+3) = (1-2*k)^2-9 := by grind
  omega

theorem attained : sq G (2,1)+9 = 15 ∧ sq G (1,-1)+9 = 15 := by decide

end Triangular

end LatticeFiltration.AttachmentMoments
