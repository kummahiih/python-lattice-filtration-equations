import Std

/-! Arithmetic for chapter CLXXXIX. All congruences use ordinary integer
residues. The complex Fourier and cyclotomic basis arguments are in the text. -/
namespace SievePeriods

/-- The order 2,3,5,7 is used on one period. -/
def seven (r : Nat) : Bool :=
  r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 == 0

def row (s r : Nat) : Bool :=
  r == s || r == s + 42 || r == s + 84 || r == s + 126

/-- From the class of 3, shifts -2 and +2 hit the two rows respectively. -/
theorem crossings : ∀ r : Fin 210,
    (seven r.val = (row 7 r.val || row 77 r.val)) ∧
    ((seven r.val && (r.val + 2) % 6 == 3) = row 7 r.val) ∧
    ((seven r.val && (r.val + 208) % 6 == 3) = row 77 r.val) := by
  decide +kernel

/-- Coordinates a + bτ, where τ² = 1 - τ. -/
abbrev Quad := Int × Int

def mul (u v : Quad) : Quad :=
  (u.1*v.1 + u.2*v.2, u.1*v.2 + u.2*v.1 - u.2*v.2)

def oneMinus (w : Quad) : Quad := (1-w.1, -w.2)

/-- Coefficients in ascending order of (1+z)(1-λz+z²). -/
def cubic (lam : Quad) : List Quad :=
  [(1,0), oneMinus lam, oneMinus lam, (1,0)]

def weights : List Quad := [(1,0), (0,-1), (0,-1), (1,0)]

theorem two_cubics :
    weights = cubic (1,1) ∧
    weights.map (fun x => mul x x) = cubic (0,1) := by
  decide +kernel

/-- A nonzero product cannot disappear from both parity combinations. -/
theorem two_blocks (a b : Int) :
    a + b = 0 ∧ a - b = 0 ↔ a = 0 ∧ b = 0 := by omega

/-- After reduction by 1+z+z², a zero triple must be constant.
A cyclic permutation of the three coefficients makes no difference. -/
theorem three_blocks (a b c : Int) :
    a - c = 0 ∧ b - c = 0 ↔ a = b ∧ b = c := by omega

/-- The eight coefficients after reduction of the three rows of four
crossing products modulo Φ₁₅, together with the zero-frequency sum. -/
def constraints (a b c d e f g h i j k l : Int) : Prop :=
  a-h-i+l = 0 ∧ b+h-j-l = 0 ∧ c-k = 0 ∧ d-h = 0 ∧ h-l = 0 ∧
  e-h-i+l = 0 ∧ f-j = 0 ∧ g+h-k-l = 0 ∧
  a+b+c+d+e+f+g+h+i+j+k+l = 0

theorem repeated_root_lattice (a b c d e f g h i j k l : Int) :
    constraints a b c d e f g h i j k l ↔
    e = a ∧ f = b ∧ g = c ∧ h = d ∧ i = a ∧ j = b ∧ k = c ∧ l = d ∧
    a+b+c+d = 0 := by
  unfold constraints
  omega

/-- The basis e₀-e₁, e₁-e₂, e₂-e₃, repeated three times. -/
theorem root_gram (x y z : Int) :
    3*(x*x + (y-x)*(y-x) + (z-y)*(z-y) + (-z)*(-z)) =
      6*x*x + 6*y*y + 6*z*z - 6*x*y - 6*y*z := by
  grind

/-- Sum of squares before the row is repeated. -/
def cost : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + cost xs

theorem full_cost (w : List Int) (h : ∀ x ∈ w, x ≠ 0) :
    3 * w.length ≤ 3 * cost w := by
  induction w with
  | nil => simp [cost]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hpos : 0 < x.natAbs := by omega
    have hs := Nat.mul_pos hpos hpos
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, cost]
    omega

theorem signs_attain (w : List Int) (h : ∀ x ∈ w, x = 1 ∨ x = -1) :
    cost w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with rfl | rfl <;> simp [cost, ht, Nat.add_comm]

/-- At seven, the linear sine frequencies avoid every tested mode. -/
theorem cross_seven (d : Int) (hd : -2 ≤ d ∧ d ≤ 2) :
    (d+3) % 7 ≠ 0 ∧ (d-3) % 7 ≠ 0 := by omega

/-- In a squared amplitude the frequencies are zero and ± twice the
original sine frequency. One of the two factors cancels for each d. -/
theorem diagonal_factors (d : Int) (hd : -2 ≤ d ∧ d ≤ 2) (hn : d ≠ 0) :
    (d % 5 ≠ 0 ∧ (d+2) % 5 ≠ 0 ∧ (d-2) % 5 ≠ 0) ∨
    (d % 7 ≠ 0 ∧ (d+6) % 7 ≠ 0 ∧ (d-6) % 7 ≠ 0) := by omega

/-- A nonzero local residue never gives zero sine at the chosen frequency. -/
theorem full_support (u v : Int) (hu : u % 5 ≠ 0) (hv : v % 7 ≠ 0) :
    (2*u) % 5 ≠ 0 ∧ (6*v) % 7 ≠ 0 := by omega

end SievePeriods
