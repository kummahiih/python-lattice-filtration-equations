import Std

/-!
Empty-arc rigidity for finite trigonometric quadrature.

Use n = w - 1. In the complex specialization z is a unit complex number,
t is its inverse, c = 2 cos(π/w), and a k = sin(kπ/w). The argument uses
the recurrence and endpoint values directly. We never order the field.
Instead the nonnegative real ray is modeled by a pointed positive cone.
-/
namespace SupportQuadrature
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F]

/-- Initial polynomial with coefficients a₁ through aₙ. -/
def poly (a : Nat → F) (z : F) : Nat → F
  | 0 => 0
  | n+1 => poly a z n + a (n+1)*z^n

/-- The two boundary terms left when the recurrence is applied to an
initial segment. The argument works before the final sine endpoint. -/
theorem recurrence_identity (n : Nat) (a : Nat → F) (c z : F)
    (start : a 0 = 0)
    (recurr : ∀ k, k < n → a k + a (k+2) = c*a (k+1)) :
    (1-c*z+z*z)*poly a z n = a 1 - a (n+1)*z^n + a n*z^(n+1) := by
  induction n with
  | zero =>
    rw [poly, start, Semiring.pow_zero]
    grind
  | succ n ih =>
    have prev := ih (fun k hk => recurr k (by omega))
    have step := recurr n (by omega)
    rw [poly, Semiring.pow_succ _ (n+1), Semiring.pow_succ _ n]
    rw [Semiring.pow_succ] at prev
    grind

/-- Endpoint conditions on the recurrence, including a nonzero first entry. -/
structure Row (n : Nat) (a : Nat → F) (c : F) : Prop where
  start : a 0 = 0
  recurr : ∀ k, k < n → a k + a (k+2) = c*a (k+1)
  last : a n = a 1
  stop : a (n+1) = 0
  first : a 1 ≠ 0

variable {n : Nat} {a : Nat → F} {c : F}

theorem endpoint_identity (row : Row n a c) (z : F) :
    (1-c*z+z*z)*poly a z n = a 1*(1+z^(n+1)) := by
  rw [recurrence_identity n a c z row.start row.recurr, row.last, row.stop]
  grind

/-- Twice the real-valued test polynomial on the unit circle. -/
def test (n : Nat) (a : Nat → F) (c z t : F) : F :=
  (z+t-c) * poly a z n * poly a t n

theorem test_expansion (row : Row n a c) (z t : F) (inv : z*t = 1) :
    test n a c z t = a 1 * (t+z^n) * poly a t n := by
  have e := endpoint_identity row z
  rw [Semiring.pow_succ] at e
  unfold test
  grind

theorem inverse_powers (z t : F) (inv : z*t = 1) (k : Nat) :
    z^k*t^k = 1 := by
  rw [← CommSemiring.mul_pow, inv, Semiring.one_pow]

theorem test_zero (row : Row n a c) (z t : F) (inv : z*t = 1)
    (vanish : test n a c z t = 0) : z^(n+1) = -1 := by
  rw [test_expansion row z t inv] at vanish
  have nz := row.first
  rcases Field.of_mul_eq_zero vanish with h | h
  · rcases Field.of_mul_eq_zero h with h | h
    · exact (nz h).elim
    · rw [Semiring.pow_succ]
      grind
  · have e := endpoint_identity row t
    rw [h, Semiring.mul_zero] at e
    have e' := (Field.of_mul_eq_zero e.symm).resolve_left nz
    have key := inverse_powers z t inv (n+1)
    grind

variable {ι : Type}

/-- Finite weighted functional. Repeated sites are allowed. -/
def mean (p f : ι → F) : List ι → F
  | [] => 0
  | i :: xs => p i * f i + mean p f xs

theorem mean_congr (p f g : ι → F) (xs : List ι)
    (same : ∀ i ∈ xs, f i = g i) : mean p f xs = mean p g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [mean, mean, same i (by simp), ih (fun j hj => same j (by simp [hj]))]

theorem mean_add (p f g : ι → F) (xs : List ι) :
    mean p (fun i => f i + g i) xs = mean p f xs + mean p g xs := by
  induction xs with
  | nil => simp only [mean]; grind
  | cons i xs ih =>
    simp only [mean, ih]
    grind

theorem mean_scale (p f : ι → F) (d : F) (xs : List ι) :
    mean p (fun i => d * f i) xs = d * mean p f xs := by
  induction xs with
  | nil => simp only [mean, Semiring.mul_zero]
  | cons i xs ih =>
    simp only [mean, ih]
    grind

/-- The nonconstant moments through n vanish, in both directions. -/
def Moments (xs : List ι) (p z t : ι → F) (n : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n →
    mean p (fun i => z i ^ k) xs = 0 ∧ mean p (fun i => t i ^ k) xs = 0

theorem shifted_monomial (z t : F) (inv : z*t = 1) (k : Nat) (hk : k < n) :
    (t+z^n)*t^k = t^(k+1) + z^(n-k) := by
  have invk := inverse_powers z t inv k
  have h : z^n = z^(n-k)*z^k := by
    rw [← Semiring.pow_add, Nat.sub_add_cancel (by omega)]
  rw [h, Semiring.pow_succ]
  grind

/-- In the shifted polynomial, each partial sum has zero weighted mean
because its frequencies are in the two tested intervals. -/
theorem shifted_mean (xs : List ι) (p z t : ι → F) (a : Nat → F)
    (inv : ∀ i ∈ xs, z i * t i = 1) (mom : Moments xs p z t n)
    (k : Nat) (hk : k ≤ n) :
    mean p (fun i => (t i+(z i)^n) * poly a (t i) k) xs = 0 := by
  induction k with
  | zero =>
    simp only [poly, Semiring.mul_zero]
    clear inv mom
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [mean, ih, Semiring.mul_zero]; grind
  | succ k ih =>
    have e := mean_congr p (fun i => (t i+(z i)^n) * poly a (t i) (k+1))
      (fun i => (t i+(z i)^n) * poly a (t i) k +
        a (k+1)*(t i^(k+1)+z i^(n-k))) xs (by
          intro i hi
          have sh := shifted_monomial (z i) (t i) (inv i hi) k (by omega : k < n)
          rw [poly, ← sh]
          grind)
    rw [e, mean_add, ih (by omega), mean_scale, mean_add,
      (mom (k+1) (by omega) hk).2, (mom (n-k) (by omega) (by omega)).1]
    grind

theorem zero_mean_test (row : Row n a c) (xs : List ι) (p z t : ι → F)
    (inv : ∀ i ∈ xs, z i * t i = 1) (mom : Moments xs p z t n) :
    mean p (fun i => test n a c (z i) (t i)) xs = 0 := by
  have e := mean_congr p (fun i => test n a c (z i) (t i))
      (fun i => a 1 * ((t i+(z i)^n) * poly a (t i) n)) xs (by
        intro i hi
        rw [test_expansion row _ _ (inv i hi), Semiring.mul_assoc])
  rw [e, mean_scale, shifted_mean xs p z t a inv mom n (by omega), Semiring.mul_zero]

/-- The nonnegative real ray suffices in the complex field. -/
structure Ray (F : Type) [Field F] where
  mem : F → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  mul : ∀ {x y}, mem x → mem y → mem (x*y)
  pointed : ∀ {x y}, mem x → mem y → x+y = 0 → x = 0 ∧ y = 0

/-- No cancellation is possible in a sum of the same sign. -/
theorem pointwise_zero (r : Ray F) (xs : List ι) (p f : ι → F)
    (sign : ∀ i ∈ xs, r.mem (-(p i * f i)))
    (nz : ∀ i ∈ xs, p i ≠ 0) (vanish : mean p f xs = 0) :
    ∀ i ∈ xs, f i = 0 := by
  have closed (ys : List ι) (ok : ∀ i ∈ ys, r.mem (-(p i * f i))) :
      r.mem (-mean p f ys) := by
    induction ys with
    | nil =>
      rw [mean, show -(0 : F) = 0 by grind]
      exact r.zero
    | cons j ys ih =>
      rw [mean, show -(p j*f j + mean p f ys) = -(p j*f j) + -mean p f ys by grind]
      exact r.add (ok j (by simp)) (ih (fun k hk => ok k (by simp [hk])))
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have tail := fun i (hi : i ∈ xs) => sign i (by simp [hi])
    rw [mean] at vanish
    have split := r.pointed (sign j (by simp)) (closed xs tail) (by grind)
    intro k hk
    rcases List.mem_cons.mp hk with h | h
    · subst k
      exact (Field.of_mul_eq_zero (show p j*f j = 0 by grind)).resolve_left (nz j (by simp))
    · exact ih tail (fun i hi => nz i (by simp [hi])) (by grind) k h

/-- The empty arc assumption is c - (z+t) ≥ 0. Each site with nonzero
mass must then be a root of -1 of order dividing 2(n+1). -/
theorem arc_roots (row : Row n a c) (r : Ray F) (xs : List ι) (p z t : ι → F)
    (inv : ∀ i ∈ xs, z i * t i = 1) (mom : Moments xs p z t n)
    (pos : ∀ i ∈ xs, r.mem (p i) ∧ p i ≠ 0)
    (arc : ∀ i ∈ xs, r.mem (c - (z i + t i)))
    (sq : ∀ i ∈ xs, r.mem (poly a (z i) n * poly a (t i) n)) :
    ∀ i ∈ xs, z i^(n+1) = -1 := by
  have sign : ∀ i ∈ xs, r.mem (-(p i * test n a c (z i) (t i))) := by
    intro i hi
    have h := r.mul (pos i hi).1 (r.mul (arc i hi) (sq i hi))
    rw [show -(p i * test n a c (z i) (t i)) =
        p i * ((c - (z i + t i)) * (poly a (z i) n * poly a (t i) n)) by
          unfold test; grind]
    exact h
  have site := pointwise_zero r xs p _ sign (fun i hi => (pos i hi).2)
    (zero_mean_test row xs p z t inv mom)
  intro i hi
  exact test_zero row _ _ (inv i hi) (site i hi)

/-- The geometric kernel has mean one at each evaluation point u. -/
theorem geometric_mean (xs : List ι) (p z t : ι → F) (u : F)
    (norm : mean p (fun _ => 1) xs = 1) (mom : Moments xs p z t n)
    (k : Nat) (hk : k ≤ n) :
    mean p (fun i => poly (fun _ => 1) (u*t i) (k+1)) xs = 1 := by
  induction k with
  | zero =>
    have e := mean_congr p (fun i => poly (fun _ => 1) (u*t i) (0+1))
      (fun _ => 1) xs (by
        intro i _
        rw [poly, poly, Semiring.pow_zero]
        grind)
    exact e.trans norm
  | succ k ih =>
    have e := mean_congr p (fun i => poly (fun _ => 1) (u*t i) (k+1+1))
      (fun i => poly (fun _ => 1) (u*t i) (k+1) + u^(k+1) * (t i)^(k+1))
      xs (by
        intro i _
        rw [poly, CommSemiring.mul_pow, Semiring.one_mul])
    rw [e, mean_add, ih (by omega), mean_scale, (mom (k+1) (by omega) hk).2]
    grind

theorem geometric_eval (x : F) (m : Nat) :
    (x-1)*poly (fun _ => 1) x m = x^m-1 := by
  induction m with
  | zero => rw [poly, Semiring.pow_zero]; grind
  | succ m ih => rw [poly, Semiring.pow_succ]; grind

theorem geometric_unit (m : Nat) :
    poly (fun _ => (1 : F)) 1 m = (m : F) := by
  induction m with
  | zero => rw [poly, Semiring.natCast_zero]
  | succ m ih =>
    rw [poly, Semiring.one_pow, ih, Semiring.natCast_succ]
    grind

theorem kernel_off_target (z t u : F) (inv : z*t = 1)
    (site : z^(n+1) = -1) (target : u^(n+1) = -1) (h : z ≠ u) :
    poly (fun _ => 1) (u*t) (n+1) = 0 := by
  have distinct : u*t-1 ≠ 0 := by
    intro he
    apply h
    grind
  have power : (u*t)^(n+1) = 1 := by
    rw [CommSemiring.mul_pow, target, ← site]
    exact inverse_powers z t inv _
  have fact := geometric_eval (u*t) (n+1)
  rw [power, show (1 : F) - 1 = 0 by grind] at fact
  exact (Field.of_mul_eq_zero fact).resolve_left distinct

theorem zero_on_support (xs : List ι) (p f : ι → F)
    (h : ∀ i ∈ xs, f i = 0) : mean p f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [mean, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    grind

/-- Every solution of u^(n+1) = -1 in the field is occupied. No
algebraic closure or dimension-counting assumption is needed. -/
theorem no_missing_root (xs : List ι) (p z t : ι → F)
    (norm : mean p (fun _ => 1) xs = 1) (inv : ∀ i ∈ xs, z i * t i = 1)
    (mom : Moments xs p z t n) (sites : ∀ i ∈ xs, z i^(n+1) = -1)
    (u : F) (target : u^(n+1) = -1) :
    ∃ i ∈ xs, z i = u := by
  apply Classical.byContradiction
  intro absent
  have zero := zero_on_support xs p (fun i => poly (fun _ => 1) (u*t i) (n+1))
    (fun i hi => kernel_off_target _ _ _ (inv i hi) (sites i hi) target
      (fun eq => absent ⟨i, hi, eq⟩))
  have one := geometric_mean xs p z t u norm mom n (by omega)
  grind

/-- The normalized total mass at each target is exactly 1/(n+1). -/
theorem equal_mass [DecidableEq F] (xs : List ι) (p z t : ι → F)
    (norm : mean p (fun _ => 1) xs = 1) (inv : ∀ i ∈ xs, z i * t i = 1)
    (mom : Moments xs p z t n) (sites : ∀ i ∈ xs, z i^(n+1) = -1)
    (u : F) (target : u^(n+1) = -1) :
    ((n+1 : Nat) : F) * mean p (fun i => if z i = u then 1 else 0) xs = 1 := by
  rw [← mean_scale]
  refine Eq.trans ?_ (geometric_mean xs p z t u norm mom n (by omega))
  apply mean_congr
  intro i hi
  by_cases h : z i = u
  · rw [ite_eq_left h, ← h, inv i hi, geometric_unit, Semiring.mul_one]
  · rw [ite_eq_right h, Semiring.mul_zero,
      kernel_off_target _ _ _ (inv i hi) (sites i hi) target h]

/-- If the closed gap condition holds, any endpoint of the arc of
angular radius π/(n+1) must occur. The sine recurrence itself shows
that the endpoint, specified by u+v=c and uv=1, has u^(n+1)=-1. -/
theorem arc_endpoint (row : Row n a c) (r : Ray F) (xs : List ι) (p z t : ι → F)
    (norm : mean p (fun _ => 1) xs = 1) (inv : ∀ i ∈ xs, z i * t i = 1)
    (mom : Moments xs p z t n)
    (pos : ∀ i ∈ xs, r.mem (p i) ∧ p i ≠ 0)
    (arc : ∀ i ∈ xs, r.mem (c - (z i + t i)))
    (sq : ∀ i ∈ xs, r.mem (poly a (z i) n * poly a (t i) n))
    (u v : F) (uv : u*v = 1) (endpoint : u+v = c) :
    ∃ i ∈ xs, z i = u := by
  have roots := arc_roots row r xs p z t inv mom pos arc sq
  refine no_missing_root xs p z t norm inv mom roots u ?_
  apply test_zero row u v uv
  unfold test
  grind

/-- A normalized rule whose nodes all lie strictly outside that arc
cannot have all the required moments zero. -/
theorem strict_gap (row : Row n a c) (r : Ray F) (xs : List ι) (p z t : ι → F)
    (norm : mean p (fun _ => 1) xs = 1) (inv : ∀ i ∈ xs, z i * t i = 1)
    (pos : ∀ i ∈ xs, r.mem (p i) ∧ p i ≠ 0)
    (arc : ∀ i ∈ xs, r.mem (c - (z i + t i)) ∧ z i + t i ≠ c)
    (sq : ∀ i ∈ xs, r.mem (poly a (z i) n * poly a (t i) n))
    (u v : F) (uv : u*v = 1) (endpoint : u+v = c) :
    ¬ Moments xs p z t n := by
  intro mom
  obtain ⟨i, hi, h⟩ := arc_endpoint row r xs p z t norm inv mom pos
    (fun j hj => (arc j hj).1) sq u v uv endpoint
  have hi' := inv i hi
  apply (arc i hi).2
  grind

/-! Removing the recurrence and square-positivity input assumptions.
At u = exp(iπ/w), v = u⁻¹, the following row is 4 sin(π/w) sin(kπ/w).
Using the product avoids division by a complex scalar. -/

def sineRow (u v : F) (k : Nat) : F := (v-u)*(u^k-v^k)

theorem sine_row (u v : F) (uv : u*v = 1) (distinct : u ≠ v)
    (root : u^(n+1) = -1) : Row n (sineRow u v) (u+v) := by
  have invpower := inverse_powers u v uv (n+1)
  have vroot : v^(n+1) = -1 := by grind
  have un : u^n = -v := by
    have hu := root
    rw [Semiring.pow_succ] at hu
    grind
  have vn : v^n = -u := by
    have hv := vroot
    rw [Semiring.pow_succ] at hv
    grind
  constructor
  · unfold sineRow
    rw [Semiring.pow_zero, Semiring.pow_zero]
    grind
  · intro k _
    unfold sineRow
    rw [Semiring.pow_succ _ (k+1), Semiring.pow_succ _ (k+1),
        Semiring.pow_succ _ k, Semiring.pow_succ _ k]
    grind
  · unfold sineRow
    rw [un, vn, Semiring.pow_one, Semiring.pow_one]
    grind
  · unfold sineRow
    rw [root, vroot]
    grind
  · unfold sineRow
    rw [Semiring.pow_one, Semiring.pow_one]
    intro eq
    rcases Field.of_mul_eq_zero eq with h | h <;> grind

/-- Only basic ring and positivity properties of complex conjugation
are used. In particular no order is assumed on complex numbers. -/
structure Conjugation (r : Ray F) where
  map : F → F
  zero : map 0 = 0
  one : map 1 = 1
  add : ∀ x y, map (x+y) = map x + map y
  sub : ∀ x y, map (x-y) = map x - map y
  mul : ∀ x y, map (x*y) = map x * map y
  norm : ∀ x, r.mem (x * map x)

theorem conjugate_power {r : Ray F} (bar : Conjugation r) (z : F) (k : Nat) :
    bar.map (z^k) = bar.map z ^ k := by
  induction k with
  | zero => rw [Semiring.pow_zero, bar.one, Semiring.pow_zero]
  | succ k ih => rw [Semiring.pow_succ, bar.mul, ih, Semiring.pow_succ]

theorem conjugate_poly {r : Ray F} (bar : Conjugation r) (u v z : F)
    (hu : bar.map u = v) (hv : bar.map v = u) (k : Nat) :
    bar.map (poly (sineRow u v) z k) = poly (sineRow u v) (bar.map z) k := by
  induction k with
  | zero => rw [poly, bar.zero, poly]
  | succ k ih =>
    simp only [poly, bar.add, ih, bar.mul, conjugate_power]
    unfold sineRow
    rw [bar.mul, bar.sub, bar.sub, conjugate_power, conjugate_power, hu, hv]
    grind

/-- Quadrature covering bound in purely algebraic form. For w=n+1,
choose conjugate unit endpoints u,v of the centered angle interval
[-π/w,π/w]. A positive normalized rule with all nodes strictly outside
the closed interval misses at least one of the tested moments. -/
theorem covering_bound (n : Nat) (r : Ray F) (bar : Conjugation r)
    (u v : F) (uv : u*v = 1) (distinct : u ≠ v) (root : u^(n+1) = -1)
    (hu : bar.map u = v) (hv : bar.map v = u)
    (xs : List ι) (p z t : ι → F)
    (norm : mean p (fun _ => 1) xs = 1) (inv : ∀ i ∈ xs, z i * t i = 1)
    (conj : ∀ i ∈ xs, bar.map (z i) = t i)
    (pos : ∀ i ∈ xs, r.mem (p i) ∧ p i ≠ 0)
    (arc : ∀ i ∈ xs, r.mem (u+v - (z i + t i)) ∧ z i + t i ≠ u+v) :
    ¬ Moments xs p z t n := by
  apply strict_gap (sine_row u v uv distinct root) r xs p z t norm inv pos arc _ u v uv rfl
  intro i hi
  rw [← conj i hi, ← conjugate_poly bar _ _ _ hu hv]
  exact bar.norm _

end SupportQuadrature
