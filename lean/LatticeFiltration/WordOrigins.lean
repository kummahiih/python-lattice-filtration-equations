import Std.Tactic

/-!
Shared middle positions in a word. We use counts with the sampling
denominators cleared. Square roots are taken separately for each row.
No probabilities, category API or lattice reduction algorithm are assumed.
-/
namespace LatticeFiltration.WordOrigins

variable {α : Type} [DecidableEq α]

private def hit (c x : α) : Nat := if c = x then 1 else 0

/-- Count scattered subsequences by skipping or using the first letter.
Using it always passes to the strict suffix, even for equal letters. -/
def singles (x : α) : List α → Nat
  | [] => 0
  | c :: w => singles x w + hit c x

def pairs (x y : α) : List α → Nat
  | [] => 0
  | c :: w => pairs x y w + (if c = x then singles y w else 0)

def triples (x y z : α) : List α → Nat
  | [] => 0
  | c :: w => triples x y z w + hit c x * pairs y z w

/-- One row per y. Record the x count before it and the z count after it.
The accumulator counts x letters in the already scanned prefix. -/
def rows (x y z : α) (seen : Nat) : List α → List (Nat × Nat)
  | [] => []
  | c :: w =>
    let tail := rows x y z (seen + hit c x) w
    if c = y then (seen, singles z w) :: tail else tail

/-- Ordered draws with replacement on the same side give square counts. -/
theorem root_square (n : Nat) : Nat.sqrt (n*n) = n := by
  have lo := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (n*n))
  have hi := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (n*n))
  omega

/-- Mixed Gram entry of the two integer root columns. -/
def mixed : List (Nat × Nat) → Nat
  | [] => 0
  | (l,r) :: rest => Nat.sqrt (l*l) * Nat.sqrt (r*r) + mixed rest

/-- Each earlier x can be followed by any remaining yz pair. -/
theorem mixed_suffix (x y z : α) (w : List α) (seen : Nat) :
    mixed (rows x y z seen w) = triples x y z w + seen * pairs y z w := by
  induction w generalizing seen with
  | nil => simp [rows, mixed, triples, pairs]
  | cons c w ih =>
    by_cases h : c = y
    · simp only [rows, ite_eq_left h, mixed, root_square, ih, triples, pairs,
        Nat.add_mul, Nat.mul_add] <;> omega
    · simp only [rows, ite_eq_right h, ih, triples, pairs,
        Nat.add_zero, Nat.add_mul] <;> omega

theorem mixed_eq_triples (x y z : α) (w : List α) :
    mixed (rows x y z 0 w) = triples x y z w := by
  simpa using mixed_suffix x y z w 0

/-- Ordered choices on opposite sides, counting both orders. -/
def opposite : List (Nat × Nat) → Nat
  | [] => 0
  | (l,r) :: rest => l*r + r*l + opposite rest

theorem opposite_eq_twice (rs : List (Nat × Nat)) :
    opposite rs = 2 * mixed rs := by
  induction rs with
  | nil => simp [opposite, mixed]
  | cons p rs ih =>
    rcases p with ⟨l,r⟩
    rw [opposite, mixed, root_square, root_square, ih, Nat.mul_comm r l, Nat.mul_add]
    omega

/-- For equal outer letters, opposite sides are exactly the disagreements. -/
theorem disagreement (x y : α) (w : List α) :
    opposite (rows x y x 0 w) = 2 * triples x y x w := by
  rw [opposite_eq_twice, mixed_eq_triples]

/-- Same-side draws may repeat a position. Remove the diagonal, then
the two orders of a distinct pair give twice its subsequence count. -/
theorem square_split (z : α) (w : List α) :
    singles z w * singles z w = singles z w + 2 * pairs z z w := by
  induction w with
  | nil => simp [singles, pairs]
  | cons c w ih =>
    by_cases h : c = z
    · simp only [singles, pairs, hit, ite_eq_left h, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_one] <;> omega
    · simpa only [singles, pairs, hit, ite_eq_right h, Nat.add_zero] using ih

def rightSquare : List (Nat × Nat) → Nat
  | [] => 0
  | (_,r) :: rest => r*r + rightSquare rest

/-- The diagonal entry records yz pairs and yzz triples. -/
theorem right_square_eq (x y z : α) (w : List α) (seen : Nat) :
    rightSquare (rows x y z seen w) = pairs y z w + 2 * triples y z z w := by
  induction w generalizing seen with
  | nil => simp [rows, rightSquare, pairs, triples]
  | cons c w ih =>
    by_cases h : c = y
    · simp only [rows, ite_eq_left h, rightSquare, square_split, ih, triples, pairs,
        hit, Nat.one_mul, Nat.mul_add] <;> omega
    · simp only [rows, ite_eq_right h, ih, triples, pairs,
        hit, Nat.zero_mul, Nat.add_zero] <;> omega

/-- For a balanced Gram with diagonal q and mixed entry m, compare the
squared norm of the difference direction, squared again, with the
determinant. The positive factor q-m is essential for cancellation. -/
theorem balanced_threshold (q m : Nat) (h : m < q) :
    4 * (q-m)^2 < (q-m) * (q+m) ↔ 3 * (q+m) < 8 * m := by
  have hp : 0 < q-m := by omega
  rw [Nat.pow_two, Nat.mul_left_comm 4 (q-m) (q-m), Nat.mul_lt_mul_left hp]
  omega

example :
    opposite (rows 'a' 'b' 'a' 0 ['a','b','a','b','a']) = 8 ∧
    opposite (rows 'a' 'b' 'a' 0 ['b','a','a','a','b']) = 0 := by decide

end LatticeFiltration.WordOrigins
