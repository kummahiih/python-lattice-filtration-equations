import Std

/-!
Arithmetic and algebra of rigidity at L = 2w, A = 13 or 14, q = 5.
The two-carry lemma starts from constant squared crossing products.
The single-carry sign argument assumes the paired Parseval identity and
strict positivity of its frequency factors. No analytic or complex
Hilbert-space structure is postulated on the ordered field.
-/
namespace SupportRigidity

/-- At separation above 26, a V-to-U-to-V arc has length at least 60.
Equality fixes the U position and the type of the second V site. -/
theorem separated_arc (A x u y : Int) (lo : 13 ≤ A)
    (vx : x % 30 = 5 ∨ x % 30 = 25) (uu : u % 6 = 3)
    (vy : y % 30 = 5 ∨ y % 30 = 25)
    (left : 2*A < u-x) (right : 2*A < y-u) :
    60 ≤ y-x ∧ (y-x = 60 → A = 13 ∧ x % 30 = y % 30 ∧
      ((x % 30 = 5 ∧ u-x = 28) ∨ (x % 30 = 25 ∧ u-x = 32))) := by
  omega

/-- For a row at r, the tested carries into V₅ are zero and one,
except for r=3 where the second carry is minus one and needs A≥14. -/
theorem carries_to_five (A r : Int) (lo : 13 ≤ A) (hr : 0 ≤ r ∧ r < 30)
    (allowed : r % 6 = 3 ∨ r = 25) :
    -2*A ≤ 5-r ∧ 5-r ≤ 2*A ∧
    (r ≠ 3 → -2*A ≤ 35-r ∧ 35-r ≤ 2*A) ∧
    (r = 3 → ( (-2*A ≤ -25-r ∧ -25-r ≤ 2*A) ↔ 14 ≤ A)) := by
  omega

/-- The diagonal tests at ±10 and ±20 isolate the two V rows.
No U-to-U term can contribute at these lags. -/
theorem isolated_lags (h x : Int)
    (lag : h = 10 ∨ h = -20 ∨ h = -10 ∨ h = 20) :
    (x % 6 = 3 → (x+h) % 6 ≠ 3) ∧
    ((x % 30 = 5 ∨ x % 30 = 25) → ((x+h) % 30 = 5 ∨ (x+h) % 30 = 25) →
      ((x % 30 = 25 ∧ (x+h) % 30 = 5 ∧ (h = 10 ∨ h = -20)) ∨
       (x % 30 = 5 ∧ (x+h) % 30 = 25 ∧ (h = -10 ∨ h = 20)))) := by
  omega

open Lean.Grind
open Std

variable {F : Type} [Field F]

def total (f : Nat → F) : Nat → F
  | 0 => 0
  | n+1 => total f n + f n

/-- Telescoping the proportionality across a finite row. -/
theorem telescoping (b : Nat → F) (c d : F) (m : Nat)
    (ratio : ∀ i, i < m → c*b (i+1) = d*b i) :
    (d-c)*total b m = c*(b m - b 0) := by
  induction m with
  | zero => rw [total]; grind
  | succ m ih =>
    have prev := ih (fun i hi => ratio i (by omega))
    have step := ratio m (by omega)
    rw [total]
    grind

/-- A nonzero mean prevents a nontrivial geometric ratio. The input
a and b are the squared moduli, with the cyclic origins adjusted so
that the two tested offsets are 0 and 1. -/
theorem two_carries (a b : Nat → F) (c d : F) (L : Nat)
    (pos : 0 < L) (period : b L = b 0)
    (nz : c ≠ 0) (mass : total b L ≠ 0)
    (first : ∀ i, i < L → a i * b i = c)
    (second : ∀ i, i < L → a i * b (i+1) = d) :
    c = d ∧ ∀ i, i < L → a i = a 0 ∧ b i = b 0 := by
  have ratio : ∀ i, i < L → c*b (i+1) = d*b i := by
    intro i hi
    rw [← first i hi, ← second i hi]
    grind
  have h := telescoping b c d L ratio
  rw [period] at h
  have same : c = d := by
    have e : (d-c)*total b L = 0 := by grind
    have := (Field.of_mul_eq_zero e).resolve_right mass
    grind
  have base := first 0 pos
  have ne : b 0 ≠ 0 := by grind
  have flat : ∀ i, i < L → b i = b 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have rel := ratio i (by omega)
      have prev := ih (by omega)
      have h' : c * (b (i+1) - b 0) = 0 := by grind
      have := (Field.of_mul_eq_zero h').resolve_left nz
      grind
  refine ⟨same, ?_⟩
  intro i hi
  have bflat := flat i hi
  have h' := first i hi
  have e : (a i - a 0)*b 0 = 0 := by grind
  have := (Field.of_mul_eq_zero e).resolve_right ne
  exact ⟨by grind, bflat⟩

/-- The two conjugate frequencies of the paired identity. Write α,β
for the two Fourier coefficients at d, α',β' at -d, and r,s for the
phase factors linking the two words. -/
theorem paired_modes (a b a' b' r s y y' : F)
    (plus : b = r*a) (minus : b' = s*a') :
    (1-y)*a*((1-y')*b') + (1-y')*a'*((1-y)*b) =
      (1-y)*(1-y')*(r+s)*(a*a') := by
  grind

/-- For 0<d<w, the two-step multiplier is nontrivial and the phase
4πd/N is strictly between 0 and π/2 for N=60w. -/
theorem phase_range (d w : Int) (hd : 0 < d) (hw : d < w) :
    (2*d) % (2*w) ≠ 0 ∧ 0 < 8*d ∧ 8*d < 60*w := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Pointwise reverse ordering of the squared moduli under a fixed
positive product. Multiplication by a positive denominator turns the
claim into a negative square. -/
theorem reciprocal_sign (a b a' b' c : R) (pa : 0 < a) (pa' : 0 < a')
    (pc : 0 < c) (ab : a*b = c) (ab' : a'*b' = c) :
    (a-a')*(b-b') ≤ 0 := by
  have den := OrderedRing.mul_pos pa pa'
  have sq : 0 ≤ (a-a')^2 := OrderedRing.sq_nonneg
  have pos := OrderedRing.mul_nonneg (show 0 ≤ c by grind) sq
  have e : (a-a')*(b-b')*(a*a') = -(c*(a-a')^2) := by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right den).mp
  rw [e, Semiring.zero_mul]
  grind

theorem nonpositive_sum (f : Nat → R) (n : Nat)
    (sign : ∀ i, i < n → f i ≤ 0) : total f n ≤ 0 := by
  induction n with
  | zero => rw [total]; grind
  | succ n ih =>
    have prev := ih (fun i hi => sign i (by omega))
    have step := sign n (by omega)
    rw [total]
    grind

theorem nonnegative_sum (f : Nat → R) (n : Nat)
    (sign : ∀ i, i < n → 0 ≤ f i) : 0 ≤ total f n := by
  induction n with
  | zero => rw [total]; grind
  | succ n ih =>
    have prev := ih (fun i hi => sign i (by omega))
    have step := sign n (by omega)
    rw [total]
    grind

theorem positive_factors (f g : Nat → R) (n : Nat)
    (weight : ∀ i, i < n → 0 < g i) (pos : ∀ i, i < n → 0 ≤ f i)
    (bound : total (fun i => g i*f i) n ≤ 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have positive : ∀ i, i < n+1 → 0 ≤ g i*f i := by
      intro i hi
      have h := weight i hi
      exact OrderedRing.mul_nonneg (by grind) (pos i hi)
    have prev := nonnegative_sum (fun i => g i*f i) n
      (fun i hi => positive i (by omega))
    have last := positive n (by omega)
    rw [total] at bound
    intro i hi
    by_cases h : i = n
    · subst i
      have nz : g n ≠ 0 := by have := weight n hi; grind
      exact (Field.of_mul_eq_zero (show g n*f n = 0 by grind)).resolve_left nz
    · exact ih (fun i hi => weight i (by omega)) (fun i hi => pos i (by omega))
        (by grind) i (by omega)

/-- On a cyclic row, take L=2w, extend both inputs periodically, and
let m=w-1. The i-th spectral energy E i is |â(i+1)|², and G i includes
the paired phase, difference multiplier and Parseval normalization.
Only the values up to L+1 of the two inputs are used. -/
theorem single_carry (a b E G : Nat → R) (c : R) (L m : Nat)
    (pc : 0 < c) (pa : ∀ i, i < L+2 → 0 < a i)
    (prod : ∀ i, i < L+2 → a i*b i = c)
    (energy : ∀ i, i < m → 0 ≤ E i)
    (factor : ∀ i, i < m → 0 < G i)
    (parseval : total (fun i => (a i-a (i+2))*(b i-b (i+2))) L =
      total (fun i => G i*E i) m) :
    ∀ i, i < m → E i = 0 := by
  apply positive_factors E G m factor energy
  rw [← parseval]
  apply nonpositive_sum
  intro i hi
  exact reciprocal_sign _ _ _ _ c (pa i (by omega)) (pa (i+2) (by omega))
    pc (prod i (by omega)) (prod (i+2) (by omega))

/-- The selected arc in the no-crossing case is unique even if we
replace its U by another inside the very same V-to-V step. -/
theorem midpoint_unique (A x u u' : Int) (lo : 13 ≤ A)
    (vx : x % 30 = 5 ∨ x % 30 = 25) (uu : u % 6 = 3) (uu' : u' % 6 = 3)
    (first : 2*A < u-x ∧ 2*A < x+60-u)
    (second : 2*A < u'-x ∧ 2*A < x+60-u') : u = u' := by
  omega

/-- All occupied nodes in a fixed residue modulo 60 have the same
w-th power. The adjacent tested frequencies then differ by this factor. -/
theorem frequency_shift (p z : Nat → F) (s : F) (d w : Int) (m : Nat)
    (nz : ∀ i, i < m → z i ≠ 0) (fixed : ∀ i, i < m → z i ^ w = s) :
    total (fun i => p i * z i ^ (d+w)) m =
      s * total (fun i => p i * z i ^ d) m := by
  induction m with
  | zero => simp only [total]; grind
  | succ m ih =>
    have prev := ih (fun i hi => nz i (by omega)) (fun i hi => fixed i (by omega))
    rw [total, total, prev, Field.zpow_add (nz m (by omega)),
        fixed m (by omega)]
    grind

/-- For d=-w+1,...,-1 use both d and d+w. Distinct offset phases
force the common moments at both frequencies to vanish. -/
theorem offset_moments (p q z t : Nat → F) (s r : F) (d w : Int) (m : Nat)
    (nz : ∀ i, i < m → z i ≠ 0) (nt : ∀ i, i < m → t i ≠ 0)
    (first : ∀ i, i < m → z i ^ w = s) (second : ∀ i, i < m → t i ^ w = r)
    (apart : s ≠ r)
    (low : total (fun i => p i*z i^d) m = total (fun i => q i*t i^d) m)
    (high : total (fun i => p i*z i^(d+w)) m = total (fun i => q i*t i^(d+w)) m) :
    total (fun i => p i*z i^d) m = 0 ∧ total (fun i => p i*z i^(d+w)) m = 0 := by
  have a := frequency_shift p z s d w m nz first
  have b := frequency_shift q t r d w m nt second
  have e : (s-r)*total (fun i => p i*z i^d) m = 0 := by grind
  have zero := (Field.of_mul_eq_zero e).resolve_left (show s-r ≠ 0 by grind)
  exact ⟨zero, by grind⟩

/-- Given the inverse-transform alternating products and their conjugates,
the squared product is constant, and both rows are full whenever the
alternating coefficient is nonzero. -/
theorem alternating_products (u u' v v' : Nat → F) (c c' : F) (L : Nat)
    (nz : c ≠ 0)
    (prod : ∀ i, i < L → u i * v' i = c*(-1)^i)
    (conj : ∀ i, i < L → u' i * v i = c'*(-1)^i) :
    ∀ i, i < L → u i ≠ 0 ∧ v' i ≠ 0 ∧
      (u i*u' i)*(v i*v' i) = c*c' := by
  intro i hi
  have eq := prod i hi
  have eq' := conj i hi
  have square : (-1 : F)^i * (-1 : F)^i = 1 := by
    rw [← CommSemiring.mul_pow, show (-1 : F)*(-1) = 1 by grind, Semiring.one_pow]
  have ne : c*(-1)^i ≠ 0 := by
    intro he
    have := (Field.of_mul_eq_zero he).resolve_left nz
    grind
  refine ⟨by grind, by grind, ?_⟩
  rw [show (u i*u' i)*(v i*v' i) = (u i*v' i)*(u' i*v i) by grind, eq, eq']
  grind

/-- Distribute a global length budget over an arbitrary chain, retaining
the exact start of every arc in the equality case. -/
theorem equal_steps (x : Nat → Int) (n : Nat)
    (step : ∀ i, i < n → 60 ≤ x (i+1) - x i) :
    x 0 + 60*n ≤ x n ∧
    (x n ≤ x 0 + 60*n → ∀ i, i ≤ n → x i = x 0 + 60*i) := by
  induction n with
  | zero =>
    constructor
    · omega
    · intro _ i hi
      have : i = 0 := by omega
      subst i
      omega
  | succ n ih =>
    obtain ⟨le, rigid⟩ := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    constructor
    · omega
    · intro bound i hi
      by_cases prev : i ≤ n
      · exact rigid (by omega) i prev
      · have : i = n+1 := by omega
        subst i
        omega

/-- At L=2w the w selected pairs exhaust the whole 60w-site circle.
The selected sites therefore lie in two fixed and distinct classes
modulo 60. The two orientations correspond to offsets 28 and 32. -/
theorem separated_layout (A : Int) (w : Nat) (x u : Nat → Int)
    (lo : 13 ≤ A) (pos : 0 < w) (closed : x w = x 0 + 60*w)
    (vx : ∀ i, i ≤ w → x i % 30 = 5 ∨ x i % 30 = 25)
    (uu : ∀ i, i < w → u i % 6 = 3)
    (sep : ∀ i, i < w → 2*A < u i - x i ∧ 2*A < x (i+1) - u i) :
    A = 13 ∧ ∃ offset : Int, (offset = 28 ∨ offset = 32) ∧
      ∀ i, i < w → x i = x 0 + 60*i ∧ u i = x 0 + offset + 60*i := by
  have steps (i : Nat) (hi : i < w) :=
    separated_arc A (x i) (u i) (x (i+1)) lo (vx i (by omega)) (uu i hi)
      (vx (i+1) (by omega)) (sep i hi).1 (sep i hi).2
  have all := (equal_steps x w (fun i hi => (steps i hi).1)).2 (by omega)
  have detail (i : Nat) (hi : i < w) :=
    (steps i hi).2 (by have := all i (by omega); have := all (i+1) hi; omega)
  have start := detail 0 pos
  refine ⟨start.1, u 0 - x 0, by omega, ?_⟩
  intro i hi
  have step := detail i hi
  have eq := all i (by omega)
  omega

end SupportRigidity
