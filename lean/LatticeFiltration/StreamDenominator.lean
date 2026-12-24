import Std

/-!
DSP III. A denominator witness gives a finite boundary condition for
the entire tower. We use integer streams so a word need not be recast
when the horizon changes. The coefficient stream b need not be polynomial.
-/
namespace LatticeFiltration.StreamDenominator

abbrev Word := Nat → Int

def shift (x : Word) : Word
  | 0 => 0
  | i+1 => x i

/-- Subtract one multiple of b and delete the first coordinate.
This operation is used for testing only when the division is exact. -/
def peel (b x : Word) : Word := fun i => x (i+1) - x 0 / b 0 * b (i+1)

theorem split (b x : Word) (h : b 0 ∣ x 0) :
    (fun i => x i - x 0 / b 0 * b i) = shift (peel b x) := by
  funext i
  cases i with
  | zero => simp [Int.ediv_mul_cancel h, shift]
  | succ i => rfl

/-- For subgroups, translate follows from b being admissible at every
length. Only the first pivot at m+1 is required. -/
structure Witness (K : Nat → Word → Prop) (b : Word) (m : Nat) : Prop where
  nonzero : b 0 ≠ 0
  empty : ∀ x, K 0 x
  shorten : ∀ n x, K (n+1) x → K n x
  leading : ∀ n x, K (n+1) (shift x) ↔ K n x
  translate : ∀ n x (c : Int), K n (fun i => x i - c * b i) ↔ K n x
  pivot : ∀ x, K (m+1) x → b 0 ∣ x 0

variable {K L : Nat → Word → Prop} {b : Word} {m : Nat}

theorem Witness.truncate (h : Witness K b m) {a n : Nat} (ha : a ≤ n)
    (x : Word) (hx : K n x) : K a x := by
  induction n with
  | zero => rw [show a = 0 by omega]; exact h.empty x
  | succ n ih =>
    by_cases he : a = n+1
    · exact he.symm ▸ hx
    · exact ih (by omega) (h.shorten _ _ hx)

theorem Witness.step (h : Witness K b m) (n : Nat) (x : Word) (d : b 0 ∣ x 0) :
    K (n+1) x ↔ K n (peel b x) := by
  rw [← h.translate (n+1) x (x 0 / b 0), split b x d, h.leading]

theorem Witness.recur (h : Witness K b m) (n : Nat) (hn : m ≤ n) (x : Word) :
    K (n+1) x ↔ b 0 ∣ x 0 ∧ K n (peel b x) := by
  constructor
  · intro hx
    have d := h.pivot x (h.truncate (by omega) x hx)
    exact ⟨d, (h.step n x d).mp hx⟩
  · rintro ⟨d,hx⟩
    exact (h.step n x d).mpr hx

/-- A common denominator and one finite test suffice. Shorter horizons
are recovered by leading zeros, even if some prefixes have no continuation. -/
theorem determine (h : Witness K b m) (g : Witness L b m)
    (base : ∀ x, K m x ↔ L m x) (n : Nat) (x : Word) : K n x ↔ L n x := by
  have above (k : Nat) (y : Word) : K (m+k) y ↔ L (m+k) y := by
    induction k generalizing y with
    | zero => exact base y
    | succ k ih =>
      rw [Nat.add_succ, h.recur _ (by omega), g.recur _ (by omega), ih]
  have below (k a : Nat) (ha : a+k = m) (y : Word) : K a y ↔ L a y := by
    induction k generalizing a y with
    | zero => simp at ha; subst a; exact base y
    | succ k ih =>
      rw [← h.leading, ← g.leading]
      exact ih (a+1) (by omega) _
  by_cases hn : n ≤ m
  · exact below (m-n) n (by omega) x
  · have eq := above (n-m) x
    rwa [show m + (n-m) = n by omega] at eq

def iterate (b : Word) : Nat → Word → Word
  | 0, x => x
  | k+1, x => iterate b k (peel b x)

/-- The finite boundary test disappears on infinite accepted streams. -/
theorem infinite_iff (h : Witness K b m) (x : Word) :
    (∀ n, K n x) ↔ ∀ k, b 0 ∣ iterate b k x 0 := by
  constructor
  · intro hx k
    induction k generalizing x with
    | zero => exact h.pivot x (hx _)
    | succ k ih =>
      have d := h.pivot x (hx _)
      exact ih (peel b x) (fun n => (h.step n x d).mp (hx _))
  · intro hd n
    induction n generalizing x with
    | zero => exact h.empty x
    | succ n ih =>
      exact (h.step n x (hd 0)).mpr (ih (peel b x) (fun k => hd (k+1)))

end LatticeFiltration.StreamDenominator
