import Std

/-! Arithmetic and field identities for the six-period position bound.
The overlap obstruction assumes two rows of Fourier zeros and a nonzero norm.
The passage from physical errors to overlaps is in the paper. -/
namespace SieveRadius

def three (x : Int) : Prop := x % 6 = 3

def five (x : Int) : Prop := x % 30 = 5 ∨ x % 30 = 25

/-- All difference pairs in the box arise by comparing two allowed errors. -/
theorem differences (R h : Int) (lo : -(2*R) ≤ h) (hi : h ≤ 2*R) :
    ∃ a b : Int, -R ≤ a ∧ a ≤ R ∧ -R ≤ b ∧ b ≤ R ∧ b-a = h := by
  refine ⟨if h < 0 then R else -R, (if h < 0 then R else -R) + h, ?_⟩
  split <;> omega

/-- At position radius four, only the class of 3 has a nonzero
self-shift in the tested box. -/
theorem short_shifts (x h : Int) (lo : -8 ≤ h) (hi : h ≤ 8) :
    (three x → three (x+h) → h = -6 ∨ h = 0 ∨ h = 6) ∧
    (five x → five (x+h) → h = 0) := by
  unfold three five
  omega

/-- The two cross comparisons have the same source. The second crosses
the boundary to the previous cell. At +10 only a single self comparison
in the class of 5 remains. -/
theorem obstruction_sites (x : Int) :
    ((three x ∧ five (x+2)) ↔ x % 30 = 3) ∧
    ((three x ∧ five (x-8)) ↔ x % 30 = 3) ∧
    (¬ (three x ∧ three (x+10))) ∧
    ((five x ∧ five (x+10)) ↔ x % 30 = 25) := by
  unfold three five
  omega

theorem cell_indices (t : Int) :
    (30*t+3)+2 = 30*t+5 ∧
    (30*t+3)-8 = 30*(t-1)+25 ∧
    (30*(t-1)+25)+10 = 30*t+5 := by omega

/-- For the trial pattern (a,b,b,b,b), a shift by six sites
is one cyclic step of this row. -/
def weight (a b j : Int) : Int := if j % 5 = 0 then a else b

def correlation (a b k : Int) : Int :=
  ((List.range 5).map fun (j : Nat) => weight a b j * weight a b (j+k)).sum

theorem row_formulas (a b : Int) :
    correlation a b (-1) = 2*a*b + 3*b*b ∧
    correlation a b 0 = a*a + 4*b*b ∧
    correlation a b 1 = 2*a*b + 3*b*b := by
  change a*b + (b*a + (b*b + (b*b + (b*b + 0)))) = _ ∧
    a*a + (b*b + (b*b + (b*b + (b*b + 0)))) = _ ∧
    a*b + (b*b + (b*b + (b*b + (b*a + 0)))) = _
  grind

/-- Only among the indicated trial rows with b nonzero. -/
theorem row_lattice (a b : Int) (hb : b ≠ 0) :
    correlation a b 1 = 0 ↔ ∃ k : Int, a = -3*k ∧ b = 2*k := by
  rw [(row_formulas a b).2.2, show 2*a*b + 3*b*b = (2*a+3*b)*b by grind]
  rw [Int.mul_eq_zero]
  constructor
  · intro h
    exact ⟨b/2, by omega⟩
  · rintro ⟨k, ha, hk⟩
    omega

theorem row_norm (k : Int) :
    correlation (-3*k) (2*k) 0 = 25*k*k := by
  rw [(row_formulas _ _).2.1]
  grind

theorem autocorrelation :
    correlation (-3) 2 (-1) = 0 ∧ correlation (-3) 2 0 = 25 ∧
    correlation (-3) 2 1 = 0 := by
  decide +kernel

/-- Every nonzero even entry costs at least four in squared norm. -/
theorem square_bound (x : Int) (hx : x ≠ 0) : 4 - 3*(x%2) ≤ x*x := by
  have hn := Int.sq_nonneg (x-1)
  have hp := Int.sq_nonneg (x+1)
  have hn' : 0 ≤ x*x - 2*x + 1 := by grind
  have hp' : 0 ≤ x*x + 2*x + 1 := by grind
  by_cases h : x = 2 ∨ x = -2
  · rcases h with rfl | rfl <;> decide
  omega

theorem product_parity (x y : Int) (h : 1 ≤ x%2 + y%2) :
    (x*y)%2 = x%2 + y%2 - 1 := by
  rw [Int.mul_emod]
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  have hy : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> omega

/-- Among all full integer rows repeated identically in every cell.
With energy below 11 at most one entry is even, so the cyclic sum is odd. -/
theorem row_minimum (a b c d e : Int)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h : a*b + b*c + c*d + d*e + e*a = 0) :
    11 ≤ a*a + b*b + c*c + d*d + e*e := by
  have sa := square_bound a ha
  have sb := square_bound b hb
  have sc := square_bound c hc
  have sd := square_bound d hd
  have se := square_bound e he
  by_cases hnorm : 11 ≤ a*a + b*b + c*c + d*d + e*e
  · exact hnorm
  have hab := product_parity a b (by omega)
  have hbc := product_parity b c (by omega)
  have hcd := product_parity c d (by omega)
  have hde := product_parity d e (by omega)
  have hea := product_parity e a (by omega)
  omega

theorem row_attains :
    (1 : Int)*1 + 1*(-1) + (-1)*(-2) + (-2)*2 + 2*1 = 0 ∧
    (1 : Int)*1 + 1*1 + (-1)*(-1) + (-2)*(-2) + 2*2 = 11 := by
  decide +kernel

/-- The sign on six cells respects any carry, including wraparound. -/
def sign (t : Int) : Int := if t % 2 = 0 then 1 else -1

theorem carry (t k : Int) : sign ((t+k) % 6) = sign t * sign k := by
  unfold sign
  split <;> split <;> split <;> omega

open Lean.Grind

variable {F : Type} [Field F]

theorem sixth_powers (w : F) (hw : w*w = w-1) :
    w^2 = w-1 ∧ w^3 = -1 ∧ w^4 = -w ∧ w^5 = 1-w ∧ w^6 = 1 := by
  grind

/-- At the four nonzero tested frequencies the block ratios are
w, 1-w, w-1 and -w, where w² = w-1. Alternating signs negate these
ratios. At zero frequency the alternating sum also vanishes. -/
def series (r : F) : F := 1+r+r^2+r^3+r^4+r^5

theorem block_sums (w : F) (hw : w*w = w-1) :
    series w = 0 ∧ series (1-w) = 0 ∧ series (w-1) = 0 ∧
    series (-w) = 0 ∧ series (-1 : F) = 0 := by
  unfold series
  grind

/-- The six-term polynomial and its five Fourier tests at 0, ±1, ±2.
No reality assumption on the unknown coefficients is needed. -/
def poly (p : Fin 6 → F) (z : F) : F :=
  p 0 + p 1*z + p 2*z^2 + p 3*z^3 + p 4*z^4 + p 5*z^5

def zeros (w : F) (p : Fin 6 → F) : Prop :=
  poly p 1 = 0 ∧ poly p w = 0 ∧ poly p (w^5) = 0 ∧
  poly p (w^2) = 0 ∧ poly p (w^4) = 0

variable [IsCharP F 0]

theorem alternating_iff (w : F) (hw : w*w = w-1) (p : Fin 6 → F) :
    zeros w p ↔
    p 1 = -p 0 ∧ p 2 = p 0 ∧ p 3 = -p 0 ∧ p 4 = p 0 ∧ p 5 = -p 0 := by
  obtain ⟨h2, _, h4, h5, _⟩ := sixth_powers w hw
  unfold zeros
  rw [h2, h4, h5]
  unfold poly
  constructor <;> intro h <;> grind

/-- A common nonvanishing source forces the two target rows to be
proportional if both pointwise products satisfy the Fourier tests. -/
theorem proportional (w : F) (hw : w*w = w-1) (u x y : Fin 6 → F)
    (hu : ∀ t, u t ≠ 0)
    (hx : zeros w (fun t => u t * x t))
    (hy : zeros w (fun t => u t * y t)) :
    ∀ t, x 0 * y t = y 0 * x t := by
  have ha := (alternating_iff w hw _).mp hx
  have hb := (alternating_iff w hw _).mp hy
  intro t
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> grind

def pairing (z x : Fin 6 → F) : F :=
  z 0*x 0 + z 1*x 1 + z 2*x 2 + z 3*x 3 + z 4*x 4 + z 5*x 5

/-- Apply with u the conjugated source, x and y the target rows at 5
and 25 (the latter shifted back one cell), and z the conjugate of x.
Conjugating a Fourier test reverses the frequency in the tested box. -/
theorem forced_overlap (w : F) (hw : w*w = w-1) (u x y z : Fin 6 → F)
    (hu : ∀ t, u t ≠ 0) (hy0 : y 0 ≠ 0) (hnorm : pairing z x ≠ 0)
    (hx : zeros w (fun t => u t * x t))
    (hy : zeros w (fun t => u t * y t)) :
    pairing z y ≠ 0 := by
  have h := proportional w hw u x y hu hx hy
  have he : x 0 * pairing z y = y 0 * pairing z x := by
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    unfold pairing
    grind
  grind

end SieveRadius
