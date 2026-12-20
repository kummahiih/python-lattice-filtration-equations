import Std

/-!
Short Fourier windows for optional supports.

All scalar results hold over an arbitrary field. We use a Vandermonde
elimination in place of orthogonality of characters. This only needs
distinct nonzero nodes, and covers negative starting frequencies as well.
-/
namespace SupportFourier
open Lean.Grind

variable {F : Type} [Field F]

/-- Sum over indices 0 through n-1. -/
def total (n : Nat) (f : Nat → F) : F :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

theorem total_zero (n : Nat) (f : Nat → F) (h : ∀ i, i < n → f i = 0) :
    total n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [total, ih (fun i hi => h i (by omega)), h k (by omega)]
    grind

theorem total_congr (n : Nat) (f g : Nat → F) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [total, total, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem total_single (n j : Nat) (f : Nat → F) (hj : j < n)
    (h : ∀ i, i < n → i ≠ j → f i = 0) : total n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases e : j = k
    · subst j
      rw [total_zero k f (fun i hi => h i (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun i hi => h i (by omega)), h k (by omega) (by omega)]
      grind

/-- Frequency d is allowed to be negative. -/
def moment (n : Nat) (z p : Nat → F) (d : Int) : F :=
  total n (fun i => p i * z i ^ d)

theorem power_ne_zero (z : F) (hz : z ≠ 0) (d : Int) : z ^ d ≠ 0 := by
  have inv := Field.zpow_add hz d (-d)
  rw [Int.add_right_neg, Field.zpow_zero] at inv
  intro h
  rw [h, Semiring.zero_mul] at inv
  exact Field.zero_ne_one inv.symm

/-- Subtracting c times one moment from its successor multiplies each
coefficient by the corresponding node minus c. -/
theorem difference (n : Nat) (z p : Nat → F) (c : F) (d : Int)
    (nz : ∀ i, i < n → z i ≠ 0) :
    moment n z (fun i => p i * (z i - c)) d =
      moment n z p (d+1) - c * moment n z p d := by
  unfold moment
  induction n with
  | zero => simp only [total]; grind
  | succ k ih =>
    rw [total, total, total, ih (fun i hi => nz i (by omega)),
        Field.zpow_add_one (nz k (by omega))]
    grind

/-- Distinct nonzero nodes and n consecutive zero moments imply the
vanishing of every coefficient. No inverse matrix is assumed. -/
theorem vandermonde (n : Nat) (z p : Nat → F) (start : Int)
    (nz : ∀ i, i < n → z i ≠ 0)
    (sep : ∀ i j, i < j → j < n → z i ≠ z j)
    (zero : ∀ d : Int, start ≤ d → d < start + n → moment n z p d = 0) :
    ∀ i, i < n → p i = 0 := by
  induction n generalizing p with
  | zero => omega
  | succ k ih =>
    let q := fun i => p i * (z i - z k)
    have killed : ∀ d : Int, start ≤ d → d < start+k → moment k z q d = 0 := by
      intro d hd hu
      have h := difference (k+1) z p (z k) d nz
      rw [zero (d+1) (by omega) (by omega), zero d hd (by omega)] at h
      change moment k z q d + p k * (z k - z k) * z k ^ d = _ at h
      grind
    have qz := ih q (fun i hi => nz i (by omega))
      (fun i j hij hj => sep i j hij (by omega)) killed
    have shorter : ∀ i, i < k → p i = 0 := by
      intro i hi
      have h : p i * (z i - z k) = 0 := qz i hi
      rcases Field.of_mul_eq_zero h with h | h
      · exact h
      · exact False.elim (sep i k hi (by omega) (by grind))
    intro i hi
    by_cases lt : i < k
    · exact shorter i lt
    have hi' : i = k := by omega
    subst i
    have h := zero start (by omega) (by omega)
    unfold moment at h
    rw [total_single (k+1) k _ (by omega) (fun i hi hne => by
      rw [shorter i (by omega), Semiring.zero_mul])] at h
    exact (Field.of_mul_eq_zero h).resolve_right (power_ne_zero _ (nz k (by omega)) start)


/-- The window -2B,...,2B is long enough for every L < 2(2B+1). -/
theorem short_window (L B : Nat) (z p : Nat → F)
    (short : L < 2*(2*B+1))
    (nz : ∀ i, i < L → z i ≠ 0)
    (sep : ∀ i j, i < j → j < L → z i ≠ z j)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → moment L z p d = 0) :
    ∀ i, i < L → p i = 0 :=
  vandermonde L z p (-2*B) nz sep (fun d hd hu => zero d hd (by omega))

theorem total_add (n m : Nat) (f : Nat → F) :
    total (n+m) f = total n f + total m (fun r => f (n+r)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, total]
    grind
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [total, ih]
    grind

theorem site_lt (M L t r : Nat) (ht : t < L) (hr : r < M) :
    M*t+r < M*L := by
  have bound := Nat.mul_le_mul_left M (show t+1 ≤ L by omega)
  rw [Nat.mul_succ] at bound
  omega

/-- Collapse a full sum to one residue. All other terms must be zero,
but entries in the selected row are allowed to vanish too. -/
theorem one_residue (M L r : Nat) (f : Nat → F) (hr : r < M)
    (off : ∀ x, x < M*L → x%M ≠ r → f x = 0) :
    total (M*L) f = total L (fun t => f (M*t+r)) := by
  induction L with
  | zero => rw [Nat.mul_zero]; rfl
  | succ j ih =>
    rw [Nat.mul_succ, total_add]
    simp only [total]
    rw [ih (fun x hx => off x (by rw [Nat.mul_succ]; omega))]
    apply congrArg (total j (fun t => f (M*t+r)) + ·)
    apply total_single M r _ hr
    intro i hi hne
    apply off _ (site_lt M (j+1) j i (by omega) hi)
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    exact hne

/-- Minimal facts about an N-th primitive root used for separation.
The N-th power itself is immaterial for these finite sums. -/
def distinctPowers (N : Nat) (ω : F) : Prop :=
  ω ≠ 0 ∧ ∀ k : Nat, 0 < k → k < N → ω ^ k ≠ 1

theorem powers_ne {N : Nat} {ω : F} (h : distinctPowers N ω)
    (i j : Nat) (lt : i < j) (hj : j < N) : ω ^ i ≠ ω ^ j := by
  intro e
  have e' : ω ^ i * (ω ^ (j-i) - 1) = 0 := by
    have expansion := Semiring.pow_add ω i (j-i)
    rw [Nat.add_sub_of_le (by omega)] at expansion
    grind
  rcases Field.of_mul_eq_zero e' with h0 | h1
  · exact h.1 (Field.of_pow_eq_zero ω i h0)
  · exact h.2 (j-i) (by omega) (by omega) (AddCommGroup.sub_eq_zero_iff.mp h1)

/-- Vanishing of a short Fourier window on a vector supported on
a single residue class forces the entire vector to be zero. -/
theorem row_vanishes (M L B r : Nat) (ω : F) (p : Nat → F)
    (hr : r < M) (short : L < 2*(2*B+1))
    (primitive : distinctPowers (M*L) ω)
    (off : ∀ x, x < M*L → x%M ≠ r → p x = 0)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      moment (M*L) (fun x => ω ^ x) p d = 0) :
    ∀ x, x < M*L → p x = 0 := by
  let z := fun t => ω ^ (M*t+r)
  let a := fun t => p (M*t+r)
  have reduced : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → moment L z a d = 0 := by
    intro d hd hu
    have orig := zero d hd hu
    unfold moment at orig
    rw [one_residue M L r _ hr (fun x hx hne => by
      rw [off x hx hne, Semiring.zero_mul])] at orig
    exact orig
  have nz : ∀ i, i < L → z i ≠ 0 := by
    intro i _ h
    exact primitive.1 (Field.of_pow_eq_zero ω (M*i+r) h)
  have sep : ∀ i j, i < j → j < L → z i ≠ z j := by
    intro i j hij hj
    have lt := Nat.mul_lt_mul_of_pos_left hij (show M > 0 by omega)
    exact powers_ne primitive _ _ (by omega) (site_lt M L j r hj hr)
  have vanish := short_window L B z a short nz sep reduced
  intro x hx
  by_cases e : x%M = r
  · have hq : x/M < L := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
      exact hx
    have eq := vanish (x/M) hq
    unfold a at eq
    rw [← e, Nat.div_add_mod] at eq
    exact eq
  · exact off x hx e


/-- The factor in the overlap convention is ω^(d x), including d<0. -/
theorem phase (ω : F) (x : Nat) (d : Int) :
    ω ^ (d*x) = (ω ^ x) ^ d := by
  have pos : ∀ n : Nat, ω ^ ((n : Int)*x) = (ω ^ x) ^ (n : Int) := by
    intro n
    rw [← Int.natCast_mul, Field.zpow_natCast, Field.zpow_natCast]
    induction n with
    | zero => rw [Nat.zero_mul, Semiring.pow_zero, Semiring.pow_zero]
    | succ k ih =>
      rw [Nat.succ_mul, Semiring.pow_add, ih, Semiring.pow_succ]
  match d with
  | (n : Nat) => exact pos n
  | -(n + 1 : Nat) =>
    rw [Int.neg_mul, Field.zpow_neg, Field.zpow_neg, pos]

/-- Words on cyclic sites are read through their integer lifts. With the
usual conjugation and periodic lifts, this is precisely C_{UV}(h,d). -/
def cross (N : Nat) (ω : F) (star : F → F) (U V : Int → F) (h d : Int) : F :=
  total N (fun x => U x * star (V (x+h)) * ω ^ (d*x))

/-- Unique crossing at h means that any two occupied sources reaching
occupied targets have the same residue modulo M. -/
def uniqueCross (M : Nat) (U V : Int → F) (h : Int) : Prop :=
  ∀ x y : Int, U x ≠ 0 → V (x+h) ≠ 0 → U y ≠ 0 → V (y+h) ≠ 0 → x%M = y%M

/-- At each isolated lag the entire cross product vanishes pointwise.
The hypothesis on star holds for complex conjugation. No assumption
of nonvanishing anywhere on the two words is needed. -/
theorem short_cross (M L B : Nat) (ω : F) (star : F → F) (U V : Int → F) (h : Int)
    (period : 0 < M) (short : L < 2*(2*B+1))
    (primitive : distinctPowers (M*L) ω)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (unique : uniqueCross M U V h)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → cross (M*L) ω star U V h d = 0) :
    ∀ x : Nat, x < M*L → U x = 0 ∨ V (x+h) = 0 := by
  let p := fun x : Nat => U x * star (V (x+h))
  intro x hx
  by_cases hu : U x = 0
  · exact Or.inl hu
  by_cases hv : V (x+h) = 0
  · exact Or.inr hv
  have off : ∀ y, y < M*L → y%M ≠ x%M → p y = 0 := by
    intro y _ hne
    by_cases uy : U y = 0
    · unfold p
      rw [uy, Semiring.zero_mul]
    by_cases vy : V (y+h) = 0
    · unfold p
      rw [(star_zero _).mpr vy, Semiring.mul_zero]
    have eq := unique y x uy vy hu hv
    rw [← Int.natCast_emod, ← Int.natCast_emod] at eq
    omega
  have tests : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      moment (M*L) (fun i => ω ^ i) p d = 0 := by
    intro d hd hu'
    rw [← zero d hd hu']
    unfold cross moment
    apply total_congr
    intro i _
    rw [phase]
  have px := row_vanishes M L B (x%M) ω p (Nat.mod_lt x period)
    short primitive off tests x hx
  rcases Field.of_mul_eq_zero px with h0 | h0
  · exact Or.inl h0
  · exact Or.inr ((star_zero _).mp h0)

/-- For each lag between classes 3 and 5, uniqueness follows purely
from the individual support inclusions. -/
theorem five_unique (U V : Int → F) (h : Int)
    (u : ∀ x, U x ≠ 0 → x%6 = 3)
    (v : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25) :
    uniqueCross 30 U V h := by
  intro x y ux vx uy vy
  have x3 := u x ux
  have y3 := u y uy
  have x5 := v (x+h) vx
  have y5 := v (y+h) vy
  omega

/-- Specialization of short_cross to all lags at q = 5. -/
theorem five_separation (A B L : Nat) (ω : F) (star : F → F) (U V : Int → F)
    (short : L < 2*(2*B+1))
    (primitive : distinctPowers (30*L) ω)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (u : ∀ x, U x ≠ 0 → x%6 = 3)
    (v : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (zero : ∀ h d : Int, -2*A ≤ h → h ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
      cross (30*L) ω star U V h d = 0) :
    ∀ h : Int, -2*A ≤ h → h ≤ 2*A →
    ∀ x : Nat, x < 30*L → U x = 0 ∨ V (x+h) = 0 := by
  intro h lo hi
  exact short_cross 30 L B ω star U V h (by omega) short primitive star_zero
    (five_unique U V h u v) (fun d => zero h d lo hi)


/-- The diagonal test at lag 10 cannot receive any contribution from U.
This identity does not require the short-window assumption. -/
theorem three_ten (N : Nat) (ω : F) (star : F → F) (U : Int → F)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (u : ∀ x, U x ≠ 0 → x%6 = 3) (d : Int) :
    cross N ω star U U 10 d = 0 := by
  apply total_zero
  intro i _
  by_cases e : U i = 0
  · rw [e, Semiring.zero_mul, Semiring.zero_mul]
  have at_i := u i e
  have h : U (i+10) = 0 := by
    apply Classical.byContradiction
    intro hn
    have at_j := u (i+10) hn
    omega
  rw [(star_zero _).mpr h, Semiring.mul_zero, Semiring.zero_mul]

/-- At lag +10 the only possible V-to-V residue pair is 25 to 5.
Consequently diagonal equality already forbids that pair when L<2w,
even when the common diagonals at other lags are not assumed zero. -/
theorem five_ten (B L : Nat) (ω : F) (star : F → F) (U V : Int → F)
    (short : L < 2*(2*B+1))
    (primitive : distinctPowers (30*L) ω)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (u : ∀ x, U x ≠ 0 → x%6 = 3)
    (v : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (diag : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      cross (30*L) ω star U U 10 d = cross (30*L) ω star V V 10 d) :
    ∀ x : Nat, x < 30*L → V x = 0 ∨ V (x+10) = 0 := by
  have unique : uniqueCross 30 V V 10 := by
    intro x y vx vx' vy vy'
    have h₁ := v x vx
    have h₂ := v (x+10) vx'
    have h₃ := v y vy
    have h₄ := v (y+10) vy'
    omega
  apply short_cross 30 L B ω star V V 10 (by omega) short primitive star_zero unique
  intro d hd hu
  rw [← diag d hd hu]
  exact three_ten _ ω star U star_zero u d

/-- Separation on a circle means all lifts of the displacement avoid the
tested interval. Here periodicity is required only for the target word. -/
theorem cyclic_gap (N A : Nat) (U V : Int → F)
    (periodic : ∀ y k : Int, V (y+k*N) = V y)
    (sep : ∀ h : Int, -2*A ≤ h → h ≤ 2*A →
      ∀ x : Nat, x < N → U x = 0 ∨ V (x+h) = 0)
    (x : Nat) (y k : Int) (hx : x < N) (hu : U x ≠ 0) (hv : V y ≠ 0) :
    y+k*N-x < -2*A ∨ 2*A < y+k*N-x := by
  by_cases lo : -2*A ≤ y+k*N-x
  · by_cases hi : y+k*N-x ≤ 2*A
    · have h := (sep (y+k*N-x) lo hi x hx).resolve_left hu
      rw [show (x : Int)+(y+k*N-x) = y+k*N by omega, periodic] at h
      exact False.elim (hv h)
    · omega
  · omega

/-- A direct lower bound for full occupancy in the original problem.
The tested lag 2 and a single occupied pair at sites 3 and 5 suffice. -/
theorem full_lower (L B : Nat) (ω : F) (star : F → F) (U V : Int → F)
    (pos : 0 < L) (primitive : distinctPowers (30*L) ω)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (u : ∀ x, U x ≠ 0 → x%6 = 3)
    (v : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (hu : U 3 ≠ 0) (hv : V 5 ≠ 0)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → cross (30*L) ω star U V 2 d = 0) :
    2*(2*B+1) ≤ L := by
  by_cases h : L < 2*(2*B+1)
  · have no := short_cross 30 L B ω star U V 2 (by omega) h primitive star_zero
      (five_unique U V 2 u v) zero 3 (by omega)
    exact False.elim (hv (no.resolve_left hu))
  · omega


/-! ## Orthogonal construction with L = 2(2B+1)

The words are unnormalized. All their amplitudes are real signs or zero,
so conjugation can be simplified to the identity on the second word.
-/

/-- A geometric series over a complete cycle vanishes unless its ratio is one. -/
theorem geometric (L : Nat) (f : Nat → F) (a : F)
    (step : ∀ t, f (t+1) = f t * a) (cycle : f L = f 0) (hne : a ≠ 1) :
    total L f = 0 := by
  have tel : ∀ k, total k f * (a-1) = f k - f 0 := by
    intro k
    induction k with
    | zero =>
      rw [total]
      grind
    | succ k ih =>
      rw [total, step]
      grind
  have h := tel L
  rw [cycle, AddCommGroup.sub_eq_zero_iff.mpr rfl] at h
  exact (Field.of_mul_eq_zero h).resolve_right (fun e => hne (AddCommGroup.sub_eq_zero_iff.mp e))

theorem signed_power_ne_one {N : Nat} {ω : F} (root : distinctPowers N ω)
    (d : Int) (lo : -(N : Int) < d) (hi : d < N) (nd : d ≠ 0) :
    ω ^ d ≠ 1 := by
  match d with
  | (n : Nat) =>
    rw [Field.zpow_natCast]
    exact root.2 n (by omega) (by omega)
  | -(n + 1 : Nat) =>
    intro h
    rw [Field.zpow_neg, Field.zpow_natCast, Field.inv_eq_iff_eq_iff, Field.inv_one] at h
    exact root.2 (n+1) (by omega) (by omega) h

def residue (j : Bool) : Nat := if j then 5 else 3

def multiplier (j : Bool) : F := if j then -1 else 1

/-- false selects the uniform residue 3 and true the alternating residue 5. -/
def word (j : Bool) (x : Int) : F :=
  if x % 30 = residue j then
    if j = true ∧ (x/30)%2 ≠ 0 then -1 else 1
  else 0

theorem word_shift (j : Bool) (x : Int) :
    word (F := F) j (x+30) = word j x * multiplier j := by
  cases j <;> simp [word, multiplier, residue] <;>
    split <;> repeat' first | split | omega | grind

theorem word_period (j : Bool) (x : Int) (m : Nat) :
    word (F := F) j (x+30*(2*m)) = word j x := by
  cases j <;> simp [word, residue] <;> split <;> repeat' first | split | omega | rfl

theorem word_support (j : Bool) (x : Int) :
    word (F := F) j x ≠ 0 ↔ x%30 = residue j := by
  unfold word
  split <;> repeat' first | split | grind

def summand (ω : F) (j k : Bool) (h d x : Int) : F :=
  word j x * word k (x+h) * ω ^ (d*x)

def ratio (ω : F) (j k : Bool) (d : Int) : F :=
  multiplier j * multiplier k * ω ^ (d*30)

theorem summand_step (ω : F) (nz : ω ≠ 0) (j k : Bool) (h d x : Int) :
    summand ω j k h d (x+30) = summand ω j k h d x * ratio ω j k d := by
  unfold summand ratio
  rw [show x+30+h = x+h+30 by omega, word_shift, word_shift,
      Int.mul_add, Field.zpow_add nz]
  grind

theorem summand_cycle (ω : F) (j k : Bool) (h d x : Int) (m : Nat)
    (nz : ω ≠ 0) (full : ω ^ (30*(2*m)) = 1) :
    summand ω j k h d (x+30*(2*m)) = summand ω j k h d x := by
  unfold summand
  rw [show x+30*(2*m)+h = x+h+30*(2*m) by omega, word_period, word_period,
      Int.mul_add, Field.zpow_add nz]
  have z : ω ^ (d*(30*(2*m) : Int)) = 1 := by
    rw [show (30*(2*m) : Int) = ((30*(2*m) : Nat) : Int) by omega, phase, full]
    match d with
    | (_ : Nat) => rw [Field.zpow_natCast, Semiring.one_pow]
    | -(_ + 1 : Nat) => rw [Field.zpow_neg, Field.zpow_natCast, Semiring.one_pow, Field.inv_one]
  rw [z, Semiring.mul_one]

variable [IsCharP F 0]

theorem ratio_nontrivial (ω : F) (j k : Bool) (B : Nat) (d : Int)
    (root : distinctPowers (30*(2*(2*B+1))) ω)
    (lo : -2*B ≤ d) (hi : d ≤ 2*B) (distinct : j ≠ k ∨ d ≠ 0) :
    ratio ω j k d ≠ 1 := by
  by_cases dz : d = 0
  · subst d
    cases j <;> cases k <;> simp [ratio, multiplier, Field.zpow_zero] at * <;> grind
  · intro e
    apply signed_power_ne_one root (d*60) (by omega) (by omega) (by omega)
    rw [show d*60 = d*30 + d*30 by omega, Field.zpow_add root.1]
    cases j <;> cases k <;> simp [ratio, multiplier] at e <;> grind


/-- Conjugation is only evaluated on the signed coefficients. -/
def fixesSigns (star : F → F) : Prop :=
  star 0 = 0 ∧ star 1 = 1 ∧ star (-1) = -1

omit [IsCharP F 0] in
theorem cross_row (L : Nat) (ω : F) (star : F → F) (j k : Bool) (h d : Int)
    (real : fixesSigns star) :
    cross (30*L) ω star (word j) (word k) h d =
      total L (fun t => summand ω j k h d (30*t+residue j)) := by
  have fixed : ∀ x : Int, star (word k x) = word k x := by
    intro x
    unfold word
    split
    · split
      · exact real.2.2
      · exact real.2.1
    · exact real.1
  unfold cross
  rw [one_residue 30 L (residue j) _ (by cases j <;> decide)]
  · apply total_congr
    intro i _
    rw [fixed, Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
    rfl
  · intro x _ ne
    have z : word (F := F) j x = 0 := by
      apply Classical.byContradiction
      intro h
      have e := (word_support j x).mp h
      omega
    rw [z, Semiring.zero_mul, Semiring.zero_mul]

/-- Every mixed comparison, and every comparison at a nonzero phase,
vanishes by a geometric sum. This includes both directions of all carries. -/
theorem oscillatory (B : Nat) (ω : F) (star : F → F) (j k : Bool) (h d : Int)
    (real : fixesSigns star)
    (root : distinctPowers (30*(2*(2*B+1))) ω)
    (full : ω ^ (30*(2*(2*B+1))) = 1)
    (lo : -2*B ≤ d) (hi : d ≤ 2*B) (distinct : j ≠ k ∨ d ≠ 0) :
    cross (30*(2*(2*B+1))) ω star (word j) (word k) h d = 0 := by
  rw [cross_row _ _ _ _ _ _ _ real]
  apply geometric _ _ (ratio ω j k d) _ _ (ratio_nontrivial ω j k B d root lo hi distinct)
  · intro t
    rw [show (30 : Int)*(↑(t+1) : Int)+residue j = 30*t+residue j+30 by omega]
    exact summand_step _ root.1 _ _ _ _ _
  · rw [show (30 : Int)*↑(2*(2*B+1) : Nat)+residue j =
        (30 : Int)*↑(0:Nat)+residue j+30*(2*(2*B+1)) by omega]
    exact summand_cycle ω j k h d _ (2*B+1) root.1 full

omit [IsCharP F 0] in
theorem nonzero_lag (L : Nat) (ω : F) (star : F → F) (j : Bool) (h d : Int)
    (real : fixesSigns star) (bounds : -30 < h ∧ h < 30) (hn : h ≠ 0) :
    cross (30*L) ω star (word j) (word j) h d = 0 := by
  rw [cross_row _ _ _ _ _ _ _ real]
  apply total_zero
  intro t _
  have z : word (F := F) j ((30*t+residue j : Int)+h) = 0 := by
    apply Classical.byContradiction
    intro e
    have hz := (word_support _ _).mp e
    cases j <;> simp [residue] at hz <;> omega
  unfold summand
  rw [z, Semiring.mul_zero, Semiring.zero_mul]

attribute [local instance] Semiring.natCast

omit [IsCharP F 0] in
theorem origin (L : Nat) (ω : F) (star : F → F) (j : Bool)
    (real : fixesSigns star) :
    cross (30*L) ω star (word j) (word j) 0 0 = (L : F) := by
  rw [cross_row _ _ _ _ _ _ _ real]
  have entry : ∀ t : Nat, summand ω j j 0 0 (30*t+residue j) = 1 := by
    intro t
    unfold summand
    rw [Int.add_zero, Int.zero_mul, Field.zpow_zero]
    cases j <;> simp [word, residue] <;> repeat' first | split | omega | grind
  induction L with
  | zero =>
    rw [total, Semiring.natCast_zero]
  | succ k ih =>
    rw [total, ih, entry, Semiring.natCast_add, Semiring.natCast_one]

/-- All four overlap sums for every position shift up to 14 and phase
radius B. On the diagonal the value at (0,0) is exactly L, otherwise 0.
The mixed comparisons vanish everywhere, including at the origin. -/
theorem orthogonal (B : Nat) (ω : F) (star : F → F) (j k : Bool) (h d : Int)
    (real : fixesSigns star)
    (root : distinctPowers (30*(2*(2*B+1))) ω)
    (full : ω ^ (30*(2*(2*B+1))) = 1)
    (lag : -28 ≤ h ∧ h ≤ 28) (band : -2*B ≤ d ∧ d ≤ 2*B) :
    cross (30*(2*(2*B+1))) ω star (word j) (word k) h d =
      if j = k ∧ h = 0 ∧ d = 0 then ((2*(2*B+1) : Nat) : F) else 0 := by
  by_cases distinct : j ≠ k ∨ d ≠ 0
  · split
    · grind
    exact oscillatory B ω star j k h d real root full band.1 band.2 distinct
  have jk : j = k := by grind
  have dz : d = 0 := by grind
  subst k d
  by_cases hz : h = 0
  · subst h
    simp only [ite_true, and_self]
    exact origin _ _ _ _ real
  · split
    · grind
    exact nonzero_lag _ _ _ _ _ _ real (by omega) hz



/-! ## Orthogonal construction with L = 2B+1 -/

def sparseResidue (j : Bool) : Nat := if j then 5 else 21

def sparse (j : Bool) (x : Int) : F :=
  if x % 30 = sparseResidue j then 1 else 0

omit [IsCharP F 0] in
theorem sparse_separation (j k : Bool) (x h : Int) (lag : -12 ≤ h ∧ h ≤ 12)
    (u : sparse (F := F) j x ≠ 0) (v : sparse (F := F) k (x+h) ≠ 0) :
    j = k ∧ h = 0 := by
  have hx : x % 30 = sparseResidue j := by
    unfold sparse at u
    split at u <;> grind
  have hy : (x+h) % 30 = sparseResidue k := by
    unfold sparse at v
    split at v <;> grind
  cases j <;> cases k <;> simp [sparseResidue] at hx hy ⊢ <;> omega

omit [IsCharP F 0] in
theorem sparse_row (L : Nat) (ω : F) (star : F → F) (j : Bool) (d : Int)
    (real : fixesSigns star) :
    cross (30*L) ω star (sparse j) (sparse j) 0 d =
      total L (fun t => ω ^ (d*(30*t+sparseResidue j))) := by
  unfold cross
  rw [one_residue 30 L (sparseResidue j) _ (by cases j <;> decide)]
  · apply total_congr
    intro i _
    have one : sparse (F := F) j (30*i+sparseResidue j) = 1 := by
      unfold sparse
      split
      · rfl
      · cases j <;> simp [sparseResidue] at * <;> omega
    rw [Int.add_zero, Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, one,
        real.2.1, Semiring.one_mul, Semiring.one_mul]
  · intro x _ ne
    unfold sparse
    split
    · omega
    · rw [Semiring.zero_mul, Semiring.zero_mul]

omit [IsCharP F 0] in
theorem sparse_geometric (L : Nat) (ω : F) (d : Int) (r : Nat)
    (root : distinctPowers (30*L) ω) (full : ω ^ (30*L) = 1)
    (lo : -(L : Int) < d) (hi : d < L) (nd : d ≠ 0) :
    total L (fun t => ω ^ (d*(30*t+r))) = 0 := by
  apply geometric _ _ (ω ^ (d*30)) _ _ (signed_power_ne_one root _ (by omega)
    (by omega) (by omega))
  · intro t
    rw [show (30 : Int)*↑(t+1)+r = 30*t+r+30 by omega, Int.mul_add, Field.zpow_add root.1]
  · rw [show (30 : Int)*↑L+r = ((30*L : Nat) : Int)+r by omega,
        Int.mul_add, Field.zpow_add root.1, phase, full]
    have one : (1 : F) ^ d = 1 := by
      match d with
      | (_ : Nat) => rw [Field.zpow_natCast, Semiring.one_pow]
      | -(_ + 1 : Nat) => rw [Field.zpow_neg, Field.zpow_natCast, Semiring.one_pow, Field.inv_one]
    rw [one, Semiring.one_mul]
    simp

omit [IsCharP F 0] in
/-- All four overlap sums for the two uniform sparse words, |h| ≤ 12.
The common unnormalized squared norm is 2B+1. -/
theorem sparse_orthogonal (B : Nat) (ω : F) (star : F → F) (j k : Bool) (h d : Int)
    (real : fixesSigns star)
    (root : distinctPowers (30*(2*B+1)) ω)
    (full : ω ^ (30*(2*B+1)) = 1)
    (lag : -12 ≤ h ∧ h ≤ 12) (band : -2*B ≤ d ∧ d ≤ 2*B) :
    cross (30*(2*B+1)) ω star (sparse j) (sparse k) h d =
      if j = k ∧ h = 0 ∧ d = 0 then ((2*B+1 : Nat) : F) else 0 := by
  by_cases same : j = k ∧ h = 0
  · obtain ⟨rfl, rfl⟩ := same
    rw [sparse_row _ _ _ _ _ real]
    by_cases hz : d = 0
    · subst d
      simp only [Int.zero_mul, Field.zpow_zero, and_self, ite_true]
      have hsum : ∀ L : Nat, total L (fun _ => (1 : F)) = (L : F) := by
        intro L
        induction L with
        | zero => rw [total, Semiring.natCast_zero]
        | succ k ih => rw [total, ih, Semiring.natCast_add, Semiring.natCast_one]
      exact hsum _
    · split
      · grind
      exact sparse_geometric _ _ _ _ root full (by omega) (by omega) hz
  · split
    · grind
    apply total_zero
    intro i _
    by_cases ux : sparse (F := F) j i = 0
    · rw [ux, Semiring.zero_mul, Semiring.zero_mul]
    have vx : sparse (F := F) k (i+h) = 0 := by
      apply Classical.byContradiction
      intro vy
      exact same (sparse_separation j k i h lag ux vy)
    rw [vx, real.1, Semiring.mul_zero, Semiring.zero_mul]



/-! ## Rigidity at the first missing frequency -/

section Rigidity

omit [IsCharP F 0]

theorem moment_sub (n : Nat) (z p q : Nat → F) (a : F) (d : Int) :
    moment n z (fun i => p i - a * q i) d =
      moment n z p d - a * moment n z q d := by
  unfold moment
  induction n with
  | zero =>
    simp only [total]
    grind
  | succ k ih =>
    simp only [total, ih]
    grind

theorem moment_tail (n : Nat) (z p : Nat → F) (d : Int) (h : p 0 = 0) :
    moment (n+1) z p d = moment n (fun i => z (i+1)) (fun i => p (i+1)) d := by
  unfold moment
  rw [Nat.add_comm n 1, total_add]
  have first : total 1 (fun i => p i * z i ^ d) = 0 :=
    total_zero _ _ (fun i hi => by rw [show i = 0 by omega, h, Semiring.zero_mul])
  rw [first, AddCommMonoid.zero_add]
  apply total_congr
  intro i _
  rw [Nat.add_comm]

/-- With one fewer moment than sites, the first coefficient determines
every other coefficient provided we have a comparison solution q with
q(0) = 1. This applies to any distinct nonzero nodes. -/
theorem one_missing (n : Nat) (z p q : Nat → F) (start : Int)
    (nz : ∀ i, i < n+1 → z i ≠ 0)
    (sep : ∀ i j, i < j → j < n+1 → z i ≠ z j)
    (first : q 0 = 1)
    (pz : ∀ d : Int, start ≤ d → d < start+n → moment (n+1) z p d = 0)
    (qz : ∀ d : Int, start ≤ d → d < start+n → moment (n+1) z q d = 0) :
    ∀ i, i < n+1 → p i = p 0 * q i := by
  let r := fun i => p i - p 0 * q i
  have r0 : r 0 = 0 := by
    unfold r
    rw [first, Semiring.mul_one, AddCommGroup.sub_eq_zero_iff.mpr rfl]
  have tail : ∀ d : Int, start ≤ d → d < start+n →
      moment n (fun i => z (i+1)) (fun i => r (i+1)) d = 0 := by
    intro d lo hi
    rw [← moment_tail n z r d r0]
    unfold r
    rw [moment_sub, pz d lo hi, qz d lo hi, Semiring.mul_zero,
      AddCommGroup.sub_eq_zero_iff.mpr rfl]
  have vanish := vandermonde n (fun i => z (i+1)) (fun i => r (i+1)) start
    (fun i hi => nz _ (by omega)) (fun i j hij hj => sep _ _ (by omega) (by omega)) tail
  intro i hi
  cases i with
  | zero => exact AddCommGroup.sub_eq_zero_iff.mp r0
  | succ j => exact AddCommGroup.sub_eq_zero_iff.mp (vanish j (by omega))

theorem alternating_period (w : Nat) : (-1 : F) ^ (2*w) = 1 := by
  induction w with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, Semiring.pow_add, ih]
    grind

theorem half_power (w : Nat) (hw : 0 < w) (ζ : F)
    (root : distinctPowers (2*w) ζ) (full : ζ ^ (2*w) = 1) :
    ζ ^ w = -1 := by
  rw [show 2*w = w+w by omega, Semiring.pow_add] at full
  have e : (ζ ^ w - 1) * (ζ ^ w + 1) = 0 := by grind
  have neq := root.2 w hw (by omega)
  rcases Field.of_mul_eq_zero e with h | h
  · exact False.elim (neq (AddCommGroup.sub_eq_zero_iff.mp h))
  · grind

/-- All the specified moments of the alternating vector vanish for the
even length 2w. The existence of the given root suffices in every field. -/
theorem alternating_zero (w : Nat) (hw : 0 < w) (ζ : F)
    (root : distinctPowers (2*w) ζ) (full : ζ ^ (2*w) = 1)
    (d : Int) (lo : -(w : Int) < d) (hi : d < w) :
    moment (2*w) (fun i => ζ ^ i) (fun i => (-1 : F) ^ i) d = 0 := by
  have ratio_ne : (-1 : F) * ζ ^ d ≠ 1 := by
    rw [← half_power w hw ζ root full, ← Field.zpow_natCast,
        ← Field.zpow_add root.1]
    exact signed_power_ne_one root _ (by omega) (by omega) (by omega)
  apply geometric _ _ _ _ _ ratio_ne
  · intro t
    dsimp only
    rw [Semiring.pow_succ, ← phase, ← phase, Int.natCast_add_one,
        Int.mul_add, Int.mul_one, Field.zpow_add root.1]
    grind
  · dsimp only
    rw [alternating_period w, full, Semiring.pow_zero, Semiring.pow_zero]

/-- At L = 2(2B+1), exactly the alternating multiples pass all tests at
d = -2B,...,2B. Coefficients p may be arbitrary field elements. -/
theorem alternating_iff (B : Nat) (ζ : F) (p : Nat → F)
    (root : distinctPowers (2*(2*B+1)) ζ) (full : ζ ^ (2*(2*B+1)) = 1) :
    (∀ d : Int, -2*B ≤ d → d ≤ 2*B →
       moment (2*(2*B+1)) (fun i => ζ ^ i) p d = 0) ↔
    (∀ i, i < 2*(2*B+1) → p i = p 0 * (-1 : F) ^ i) := by
  constructor
  · intro tests
    have eq : 2*(2*B+1) = (4*B+1)+1 := by omega
    rw [eq] at tests ⊢
    apply one_missing (4*B+1) (fun i => ζ ^ i) p (fun i => (-1 : F) ^ i) (-2*B)
    · intro i _ h
      exact root.1 (Field.of_pow_eq_zero _ _ h)
    · intro i j hij hj
      exact powers_ne root i j hij (by omega)
    · exact Semiring.pow_zero _
    · exact fun d lo hi => tests d lo (by omega)
    · intro d lo hi
      rw [← eq]
      exact alternating_zero _ (by omega) ζ root full d (by omega) (by omega)
  · intro shape d lo hi
    have h := alternating_zero _ (by omega) ζ root full d (by omega) (by omega)
    have h0 : moment (2*(2*B+1)) (fun i => ζ ^ i)
        (fun i => p i - p 0 * (-1 : F) ^ i) d = 0 := by
      apply total_zero
      intro i hi'
      dsimp only
      rw [AddCommGroup.sub_eq_zero_iff.mpr (shape i hi'), Semiring.zero_mul]
    rw [moment_sub, h, Semiring.mul_zero] at h0
    exact AddCommGroup.sub_eq_zero_iff.mp h0



theorem stride (ω : F) (M i : Nat) : (ω ^ M) ^ i = ω ^ (M*i) := by
  induction i with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ k ih => rw [Nat.mul_succ, Semiring.pow_succ, ih, Semiring.pow_add]

theorem total_scale (L : Nat) (f : Nat → F) (a : F) :
    total L (fun i => f i * a) = total L f * a := by
  induction L with
  | zero => simp only [total, Semiring.zero_mul]
  | succ k ih => simp only [total, ih, Semiring.right_distrib]

/-- Passing from site phases to block phases extracts a single nonzero
residue phase. The lag, including any carry, is already incorporated in p. -/
theorem row_phase (M L r : Nat) (ω : F) (p : Nat → F) (d : Int)
    (root : distinctPowers (M*L) ω)
    (hr : r < M) (off : ∀ x, x < M*L → x%M ≠ r → p x = 0) :
    total (M*L) (fun x => p x * ω ^ (d*x)) =
      moment L (fun i => (ω ^ M) ^ i) (fun i => p (M*i+r)) d * ω ^ (d*r) := by
  rw [one_residue M L r _ hr (fun x hx hne => by
    rw [off x hx hne, Semiring.zero_mul])]
  unfold moment
  rw [← total_scale]
  apply total_congr
  intro i _
  dsimp only
  rw [stride, ← phase, Int.natCast_add, Int.mul_add, Field.zpow_add root.1]
  grind

/-- Rigidity directly from the original overlap tests at L = 2(2B+1).
At a fixed isolated lag and every source residue, the row of products
is alternating, possibly identically zero. -/
theorem rigid_cross (M B : Nat) (ω : F) (star : F → F) (U V : Int → F) (h : Int)
    (period : 0 < M)
    (root : distinctPowers (M*(2*(2*B+1))) ω)
    (full : ω ^ (M*(2*(2*B+1))) = 1)
    (star_zero : ∀ a, star a = 0 ↔ a = 0)
    (unique : uniqueCross M U V h)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
       cross (M*(2*(2*B+1))) ω star U V h d = 0) :
    ∀ r : Nat, r < M → ∀ i : Nat, i < 2*(2*B+1) →
      U (M*i+r : Nat) * star (V ((M*i+r : Nat)+h)) =
        U r * star (V (r+h)) * (-1 : F) ^ i := by
  let L := 2*(2*B+1)
  let p := fun x : Nat => U x * star (V (x+h))
  intro r hr
  change ∀ i, i < L → p (M*i+r) = p r * (-1 : F) ^ i
  by_cases exists_row : ∃ t : Nat, t < L ∧ p (M*t+r) ≠ 0
  · obtain ⟨t, _, nz⟩ := exists_row
    have nonzero : ∀ x, p x ≠ 0 → U x ≠ 0 ∧ V (x+h) ≠ 0 := by
      intro x ne
      unfold p at ne
      constructor
      · intro u
        rw [u, Semiring.zero_mul] at ne
        contradiction
      · intro v
        rw [(star_zero _).mpr v, Semiring.mul_zero] at ne
        contradiction
    have off : ∀ x, x < M*L → x%M ≠ r → p x = 0 := by
      intro x _ hne
      apply Classical.byContradiction
      intro nx
      have e := unique x (M*t+r : Nat) (nonzero x nx).1 (nonzero x nx).2
        (nonzero _ nz).1 (nonzero _ nz).2
      rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at e
      omega
    have block : distinctPowers L (ω ^ M) := by
      constructor
      · exact fun hz => root.1 (Field.of_pow_eq_zero ω M hz)
      · intro i hp hi
        rw [stride]
        exact root.2 _ (Nat.mul_pos period hp) (Nat.mul_lt_mul_of_pos_left hi period)
    have cycle : (ω ^ M) ^ L = 1 := by rw [stride]; exact full
    have tests : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
        moment L (fun i => (ω ^ M) ^ i) (fun i => p (M*i+r)) d = 0 := by
      intro d lo hi
      have e := row_phase M L r ω p d root hr off
      have z : total (M*L) (fun x => p x * ω ^ (d*x)) = 0 := zero d lo hi
      rw [e] at z
      exact (Field.of_mul_eq_zero z).resolve_right (power_ne_zero ω root.1 _)
    have alt := (alternating_iff B _ _ block cycle).mp tests
    simpa only [Nat.mul_zero, Nat.zero_add] using alt
  · have all_zero : ∀ t, t < L → p (M*t+r) = 0 := by
      intro t ht
      exact Classical.byContradiction (fun h => exists_row ⟨t, ht, h⟩)
    have first := all_zero 0 (by unfold L; omega)
    rw [Nat.mul_zero, Nat.zero_add] at first
    intro i hi
    rw [all_zero i hi, first, Semiring.zero_mul]

end Rigidity

end SupportFourier
