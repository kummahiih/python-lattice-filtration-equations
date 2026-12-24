import GaussReduction
import GuardedTransport

/-!
CCXVIII. Signed area and quadratic moments in a planar lattice chart.
Use a common denominator for all vertices and another for the Gram
entries. The scale laws below account for both. All identities are
algebraic, including the polynomial primitive calculation. The passage
to real integrals and the identification of a particular cell and its
orientation are separate geometric arguments.
-/
namespace LatticeFiltration.PlanarMoments

open GuardedTransport (signedArea)

abbrev Point := Int × Int

structure Gram where
  a : Int
  b : Int
  c : Int

def sq (g : Gram) (x : Point) := GaussReduction.norm g.a g.b g.c x.1 x.2

def pair (g : Gram) (x y : Point) :=
  g.a*x.1*y.1 + g.b*(x.1*y.2+x.2*y.1) + g.c*x.2*y.2

def opposite (x : Point) : Point := (-x.1, -x.2)

def diff (x y : Point) : Point := (x.1-y.1, x.2-y.2)

/-- Twice the signed coordinate area of a triangle. -/
def area2 (p x y : Point) := signedArea (diff x p) (diff y p)

theorem area_boundary (p x y : Point) :
    area2 p x y = signedArea p x + signedArea x y + signedArea y p := by
  simp only [area2, signedArea, diff]
  grind

/-- Twelve times the oriented moment of the cone from zero to one edge. -/
def edge (g : Gram) (x y : Point) :=
  signedArea x y * (sq g x + pair g x y + sq g y)

/-- Traverse from x through a finite vertex list, ending at z. -/
def chain (E : Point → Point → Int) (z : Point) : Point → List Point → Int
  | x, [] => E x z
  | x, y::ys => E x y + chain E z y ys

def polygon (E : Point → Point → Int) (x : Point) (xs : List Point) :=
  chain E x x xs

theorem area_opposite (x y : Point) :
    signedArea (opposite x) (opposite y) = signedArea x y := by
  simp only [signedArea, opposite]
  grind

theorem edge_opposite (g : Gram) (x y : Point) :
    edge g (opposite x) (opposite y) = edge g x y := by
  rw [edge, area_opposite, edge]
  simp only [sq, GaussReduction.norm, pair, opposite]
  grind

private theorem hexagon (E : Point → Point → Int) (x y z : Point)
    (even : ∀ u v, E (opposite u) (opposite v) = E u v) :
    polygon E x [y,z,opposite x,opposite y,opposite z] =
      2 * (E x y + E y z + E z (opposite x)) := by
  have last := even z (opposite x)
  rw [show opposite (opposite x) = x by simp [opposite]] at last
  simp only [polygon, chain, even, last]
  omega

theorem hexagon_area (x y z : Point) :
    polygon signedArea x [y,z,opposite x,opposite y,opposite z] =
      2 * (signedArea x y + signedArea y z + signedArea z (opposite x)) :=
  hexagon signedArea x y z area_opposite

theorem hexagon_moment (g : Gram) (x y z : Point) :
    polygon (edge g) x [y,z,opposite x,opposite y,opposite z] =
      2 * (edge g x y + edge g y z + edge g z (opposite x)) :=
  hexagon (edge g) x y z (edge_opposite g)

/-! ## Polynomial primitives on the reference triangle

Use the parametrization p + s(x-p) + t(y-p). The inner primitive
has formal derivative 3Q in t. The outer primitive has formal
derivative 4 times the change in the inner primitive from 0 to 1-s.
The factors 3 and 4 clear every denominator. -/

structure Primitive where
  a : Int
  b : Int
  c : Int
  d : Int

def Primitive.eval (f : Primitive) (t : Int) :=
  f.a*t + f.b*t*t + f.c*t*t*t + f.d*t*t*t*t

def Primitive.deriv (f : Primitive) (t : Int) :=
  f.a + 2*f.b*t + 3*f.c*t*t + 4*f.d*t*t*t

/-- The linear term of the increment, with a polynomial remainder. -/
theorem primitive_step (f : Primitive) (t h : Int) :
    f.eval (t+h) = f.eval t + h*f.deriv t +
      h*h*(f.b + f.c*(3*t+h) + f.d*(6*t*t+4*t*h+h*h)) := by
  unfold Primitive.eval Primitive.deriv
  grind

def along (x v : Point) (s : Int) : Point := (x.1+s*v.1, x.2+s*v.2)

def inner (g : Gram) (p x y : Point) (s : Int) : Primitive :=
  let m := along p (diff x p) s
  let v := diff y p
  ⟨3*sq g m, 3*pair g m v, sq g v, 0⟩

theorem inner_derivative (g : Gram) (p x y : Point) (s t : Int) :
    (inner g p x y s).deriv t =
      3 * sq g (along (along p (diff x p) s) (diff y p) t) := by
  unfold inner
  generalize along p (diff x p) s = m
  generalize diff y p = v
  simp only [Primitive.deriv, sq, GaussReduction.norm, pair, along]
  grind

def outer (g : Gram) (p x y : Point) : Primitive :=
  let a := sq g p + pair g p y + sq g y
  let b := pair g p x + pair g x y
  let c := sq g x
  ⟨4*a, 6*b-6*a, 4*a-8*b+4*c, -a+3*b-3*c⟩

theorem outer_derivative (g : Gram) (p x y : Point) (s : Int) :
    (outer g p x y).deriv s =
      4 * ((inner g p x y s).eval (1-s) - (inner g p x y s).eval 0) := by
  simp only [inner, outer, Primitive.deriv, Primitive.eval, sq, GaussReduction.norm,
    pair, along, diff]
  grind

/-- The constant integrand has inner primitive t and outer primitive
2s-s² after doubling. Its endpoint difference is one. -/
theorem constant_integrand (s : Int) :
    (Primitive.mk 2 (-1) 0 0).deriv s = 2 * (1-s) ∧
    (Primitive.mk 2 (-1) 0 0).eval 1 - (Primitive.mk 2 (-1) 0 0).eval 0 = 1 := by
  constructor
  · simp [Primitive.deriv]; omega
  · decide

def moment12 (g : Gram) (p x y : Point) :=
  area2 p x y * ((outer g p x y).eval 1 - (outer g p x y).eval 0)

theorem triangle_formula (g : Gram) (p x y : Point) :
    moment12 g p x y =
      area2 p x y * (sq g p + sq g x + sq g y + pair g p x + pair g p y + pair g x y) := by
  unfold moment12
  apply congrArg (area2 p x y * ·)
  simp [Primitive.eval, outer]
  omega

theorem cone_formula (g : Gram) (x y : Point) :
    moment12 g (0,0) x y = edge g x y := by
  rw [triangle_formula]
  simp [area2, diff, signedArea, edge, sq, pair, GaussReduction.norm]
  grind

theorem moment_boundary (g : Gram) (p x y : Point) :
    moment12 g p x y = edge g p x + edge g x y + edge g y p := by
  rw [triangle_formula]
  simp only [area2, diff, signedArea, edge, sq, pair, GaussReduction.norm]
  grind

/-! ## Cancellation of internal edges -/

/-- The same cancellation proof treats both signed weights. -/
structure Boundary (T : Point → Point → Point → Int) (E : Point → Point → Int) : Prop where
  reverse : ∀ x y, E x y = - E y x
  formula : ∀ p x y, T p x y = E p x + E x y + E y p

theorem area_rule : Boundary area2 signedArea where
  reverse x y := by unfold signedArea; grind
  formula := area_boundary

theorem moment_rule (g : Gram) : Boundary (moment12 g) (edge g) where
  reverse x y := by unfold edge signedArea pair; grind
  formula := moment_boundary g

variable {T : Point → Point → Point → Int} {E : Point → Point → Int}

theorem Boundary.subdivide (h : Boundary T E) (p x y s : Point) :
    T p x y = T s p x + T s x y + T s y p := by
  simp only [h.formula]
  rw [h.reverse p s, h.reverse x s, h.reverse y s]
  omega

theorem Boundary.diagonal (h : Boundary T E) (p x y z : Point) :
    T p x y + T p y z = T p x z + T x y z := by
  simp only [h.formula]
  rw [h.reverse y p, h.reverse z x]
  omega

theorem Boundary.insert (h : Boundary T E) (x y z : Point) (zero : T x y z = 0) :
    E x z = E x y + E y z := by
  rw [h.formula, h.reverse z x] at zero
  omega

/-- This covers repeated vertices and subdivisions along a straight edge. -/
theorem collinear (g : Gram) (x y z : Point) (h : area2 x y z = 0) :
    signedArea x z = signedArea x y + signedArea y z ∧
    edge g x z = edge g x y + edge g y z :=
  ⟨area_rule.insert x y z h, (moment_rule g).insert x y z (by simp [moment12, h])⟩

private theorem fan_chain (h : Boundary T E) (p x z : Point) (xs : List Point) :
    chain (T p) z x xs = E p x + chain E z x xs + E z p := by
  induction xs generalizing x with
  | nil => exact h.formula p x z
  | cons y ys ih =>
    rw [chain, chain, ih, h.formula, h.reverse y p]
    omega

/-- Every closed walk gives the same signed sum for every fan apex.
No convexity, simplicity or distinctness premise is needed here. -/
theorem Boundary.fan (h : Boundary T E) (p x : Point) (xs : List Point) :
    polygon (T p) x xs = polygon E x xs := by
  unfold polygon
  rw [fan_chain h, h.reverse x p]
  omega

private theorem chain_join (E : Point → Point → Int) (x y z : Point) (xs ys : List Point) :
    chain E z x (xs ++ y::ys) = chain E y x xs + chain E z y ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append, chain, ih, chain, Int.add_assoc]

/-- Reverse the cyclic order while keeping the first vertex fixed. -/
theorem Boundary.reverse_order (h : Boundary T E) (x : Point) (xs : List Point) :
    polygon E x xs.reverse = -polygon E x xs := by
  suffices eq : ∀ y, chain E y x xs.reverse = -chain E x y xs from eq x
  induction xs with
  | nil => exact fun y => h.reverse x y
  | cons z zs ih =>
    intro y
    rw [List.reverse_cons, chain_join, ih, chain, chain, h.reverse z y]
    omega

abbrev Segment := Point × Point
abbrev Triangle := Point × Point × Point

def segments (z : Point) : Point → List Point → List Segment
  | x, [] => [(x,z)]
  | x, y::ys => (x,y) :: segments z y ys

def sides (t : Triangle) : List Segment :=
  [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

def bothWays (e : Segment) := [e,e.swap]

/-- Any finite oriented triangle list with exactly the polygon boundary
plus paired internal edges gives the same signed sum. The premise is a
permutation of directed edges with multiplicities, not a geometric
assertion about disjoint interiors. -/
theorem Boundary.triangulation (h : Boundary T E) (x : Point) (xs : List Point)
    (ts : List Triangle) (internal : List Segment)
    (balance : (ts.flatMap sides).Perm (segments x x xs ++ internal.flatMap bothWays)) :
    (ts.map (fun t => T t.1 t.2.1 t.2.2)).sum = polygon E x xs := by
  let value := fun e : Segment => E e.1 e.2
  have inside : ((internal.flatMap bothWays).map value).sum = 0 := by
    clear balance
    induction internal with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append_int, ih]
      simp only [bothWays, Prod.swap, value, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      rw [h.reverse e.1 e.2]
      omega
  have outside : ∀ y, ((segments x y xs).map value).sum = chain E x y xs := by
    clear balance
    induction xs with
    | nil => intro y; simp [segments, chain, value]
    | cons z zs ih =>
      intro y
      rw [segments, List.map_cons, List.sum_cons, ih, chain]
  have faces : ((ts.flatMap sides).map value).sum = (ts.map (fun t => T t.1 t.2.1 t.2.2)).sum := by
    clear balance
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append_int, ih,
        List.map_cons, List.sum_cons, h.formula]
      simp [sides, value, Int.add_assoc]
  have sums : ((ts.flatMap sides).map value).sum =
      ((segments x x xs ++ internal.flatMap bothWays).map value).sum :=
    (balance.map value).foldr_eq' (f := (· + ·)) (by intros; omega) 0
  rw [← faces, sums, List.map_append, List.sum_append_int, inside, outside, Int.add_zero]
  rfl

/-! ## Changes of chart and clearing denominators -/

/-- The matrix has columns u,v. -/
def linear (u v x : Point) : Point :=
  (u.1*x.1 + v.1*x.2, u.2*x.1 + v.2*x.2)

def pull (g : Gram) (u v : Point) : Gram := ⟨sq g u, pair g u v, sq g v⟩

theorem area_linear (u v x y : Point) :
    signedArea (linear u v x) (linear u v y) = signedArea u v * signedArea x y := by
  simp only [signedArea, linear]
  grind

theorem pair_linear (g : Gram) (u v x y : Point) :
    pair g (linear u v x) (linear u v y) = pair (pull g u v) x y := by
  simp only [pull, linear, pair, sq, GaussReduction.norm]
  grind

theorem pair_self (g : Gram) (x : Point) : pair g x x = sq g x := by
  unfold pair sq GaussReduction.norm
  grind

theorem sq_linear (g : Gram) (u v x : Point) :
    sq g (linear u v x) = sq (pull g u v) x := by
  rw [← pair_self, pair_linear, pair_self]

theorem edge_linear (g : Gram) (u v x y : Point) :
    edge g (linear u v x) (linear u v y) = signedArea u v * edge (pull g u v) x y := by
  rw [edge, area_linear, pair_linear, sq_linear, sq_linear, edge, Int.mul_assoc]

theorem polygon_map (F : Point → Point) (A B : Point → Point → Int) (d : Int)
    (step : ∀ x y, A (F x) (F y) = d * B x y) (x : Point) (xs : List Point) :
    polygon A (F x) (xs.map F) = d * polygon B x xs := by
  suffices h : ∀ y, chain A (F x) (F y) (xs.map F) = d * chain B x y xs from h x
  induction xs with
  | nil => exact fun y => step y x
  | cons z zs ih =>
    intro y
    rw [List.map_cons, chain, chain, ih, step, Int.mul_add]

/-- A reversed chart retains the negative sign. Reverse the vertex order
as well to recover a positive area and moment. -/
theorem transport (g : Gram) (u v x : Point) (xs : List Point) :
    polygon signedArea (linear u v x) (xs.map (linear u v)) =
      signedArea u v * polygon signedArea x xs ∧
    polygon (edge g) (linear u v x) (xs.map (linear u v)) =
      signedArea u v * polygon (edge (pull g u v)) x xs :=
  ⟨polygon_map _ _ _ _ (area_linear u v) x xs, polygon_map _ _ _ _ (edge_linear g u v) x xs⟩

def dilate (d : Int) (x : Point) : Point := (d*x.1,d*x.2)

def rescale (m : Int) (g : Gram) : Gram := ⟨m*g.a,m*g.b,m*g.c⟩

theorem scaling (g : Gram) (d m : Int) (x : Point) (xs : List Point) :
    polygon signedArea (dilate d x) (xs.map (dilate d)) =
      d*d * polygon signedArea x xs ∧
    polygon (edge (rescale m g)) (dilate d x) (xs.map (dilate d)) =
      m*d*d*d*d * polygon (edge g) x xs := by
  constructor
  · apply polygon_map
    intro u v
    simp only [dilate, signedArea]
    grind
  · apply polygon_map
    intro u v
    simp only [dilate, signedArea, edge, rescale, sq, GaussReduction.norm, pair]
    grind

/-! ## The coordinate second moment tensor -/

/-- For coordinate projections f and h this is 24 times one signed
second moment on the cone. The extra factor two clears mixed terms. -/
def entry (f h : Point → Int) (x y : Point) :=
  signedArea x y * (2*f x*h x + f x*h y + f y*h x + 2*f y*h y)

private theorem contract_chain (g : Gram) (x y : Point) (xs : List Point) :
    2 * chain (edge g) x y xs =
      g.a * chain (entry Prod.fst Prod.fst) x y xs +
      2*g.b * chain (entry Prod.fst Prod.snd) x y xs +
      g.c * chain (entry Prod.snd Prod.snd) x y xs := by
  have one (u v : Point) :
      2 * edge g u v =
        g.a * entry Prod.fst Prod.fst u v +
        2*g.b * entry Prod.fst Prod.snd u v +
        g.c * entry Prod.snd Prod.snd u v := by
    unfold edge entry sq pair GaussReduction.norm
    grind
  induction xs generalizing y with
  | nil => exact one y x
  | cons z zs ih =>
    simp only [chain, Int.mul_add]
    rw [one, ih]
    omega

theorem contract (g : Gram) (x : Point) (xs : List Point) :
    2 * polygon (edge g) x xs =
      g.a * polygon (entry Prod.fst Prod.fst) x xs +
      2*g.b * polygon (entry Prod.fst Prod.snd) x xs +
      g.c * polygon (entry Prod.snd Prod.snd) x xs :=
  contract_chain g x x xs

theorem entry_transport (f h : Point → Int) (u v x : Point) (xs : List Point) :
    polygon (entry f h) (linear u v x) (xs.map (linear u v)) =
      signedArea u v * polygon (entry (f ∘ linear u v) (h ∘ linear u v)) x xs := by
  apply polygon_map
  intro p q
  simp only [entry, area_linear, Int.mul_assoc, Function.comp_apply]

end LatticeFiltration.PlanarMoments
