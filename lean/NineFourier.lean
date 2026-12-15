import Std

/-! CLXI. Finite checks for the quadratic extension model in coordinates
a + b i, with i^2 = -1. No axioms or native evaluation are required. -/
namespace NineFourier

abbrev E := Fin 3 × Fin 3

def mul (x y : E) : E :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1)

def trace (x : E) : Fin 3 := 2*x.1
def norm (x : E) : Fin 3 := x.1^2+x.2^2

def points : List E :=
  [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)]

theorem exhaust : ∀ a b : Fin 3, let x : E := (a,b); x ∈ points := by decide
theorem distinct : points.Nodup := by decide

def orbit : List E :=
  [(1,0), (1,1), (0,2), (1,2), (2,0), (2,2), (0,1), (2,1)]

theorem generator :
    orbit.map (mul (1,1)) = orbit.drop 1 ++ orbit.take 1 ∧
    orbit.Nodup ∧ ∀ a b : Fin 3, let x : E := (a,b); x ∈ orbit ↔ x ≠ (0,0) := by decide

theorem trace_orbit : orbit.map trace = [2,2,0,2,1,1,0,1] := by decide

theorem frobenius_norm :
    ∀ a b : Fin 3, let x : E := (a,b); mul (mul x x) x = (x.1, -x.2) ∧
      mul (mul x x) (mul x x) = (norm x, 0) := by decide

theorem trace_pairing : ∀ a b : Fin 3, let x : E := (a,b); x ≠ (0,0) → ∃ c d : Fin 3, trace (mul x (c,d)) = 1 := by
  decide

/-- Count extension elements with specified trace and norm and ordered
pairs over the base field with specified sum and product. -/
def extension (s r : Fin 3) : Nat :=
  (points.filter (fun x => trace x == s && norm x == r)).length

def splitPair (s r : Fin 3) : Nat :=
  (points.filter (fun x => x.1+x.2 == s && x.1*x.2 == r)).length

theorem trace_norm_count : ∀ s r : Fin 3, extension s r + splitPair s r = 2 := by
  decide

/-- The nonzero character exponents that factor through the norm must
be trivial on the kernel generator (1+i)^2. -/
theorem descent : ∀ k : Fin 8,
    (2*k.val % 8 = 0 ↔ k.val = 0 ∨ k.val = 4) := by decide

def digits (n : Nat) := n%3 + n/3
def weight (k u : Nat) := digits ((8 - (u*k)%8)%8)

/-- With v(3)=1, the normalized order is half the digit sum. Its class
modulo one sees only parity and cannot inject all eight characters. -/
theorem classes : ∀ k : Fin 8, ∀ u : Fin 8, u.val%2 = 1 →
    weight k.val u.val % 2 = k.val % 2 := by decide

theorem failure : weight 4 1 = 2 ∧ weight 0 1 = 0 ∧ weight 1 1 = 3 := by decide

theorem conjugate_orbit : ∀ k : Fin 8, ∀ u : Fin 8,
    weight k.val (3*u.val) = weight k.val u.val := by decide

/-- Norm of 1+s in the quadratic algebra with s^2=-2. -/
theorem norm_factor (a b : Int) :
    (a-2*b)^2 + 2*(a+b)^2 = 3*(a^2+2*b^2) := by grind

/-- A scalar frequency probes the character at the t-th power of the
generator. At any odd rank, its exponent modulo eight recovers k. -/
theorem odd_probe : ∀ t k l : Fin 8, t.val % 2 = 1 →
    (t.val*k.val%8 = t.val*l.val%8 ↔ k = l) := by
  decide

/-- At rank two, exponents two and six give the same scalar ratios for
every frequency. A one-coordinate generator separates them. -/
theorem even_collision :
    (∀ j : Fin 8, 2*j.val*2%8 = 2*j.val*6%8) ∧ (2:Nat)%8 ≠ 6%8 := by decide

end NineFourier
