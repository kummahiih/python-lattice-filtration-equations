import Std.Tactic

/-!
Binary resets, the period mean and the last two classes in a dyadic lattice.
The local pair tests use scaled integer weights. The refinement law uses
exact rational weights. The window count bounds
and the passage from these local identities to the canonical filtration
are separate mathematical arguments.
-/
namespace Sieve.RootTower

/-- Change in digit j of the cofactor on the step m → m+1, in signed units. -/
def bitJump (m j : Nat) : Int :=
  (((m+1) / 2^j % 2 : Nat) : Int) - ((m / 2^j % 2 : Nat) : Int)

/-- Sum of the first d changes, each multiplied by its binary place value. -/
def weightedJump (m : Nat) : Nat → Int
  | 0 => 0
  | d+1 => weightedJump m d + 2^d * bitJump m d

/-- Reading the lowest d bits is reduction modulo 2^d. -/
theorem weightedJump_mod (m d : Nat) :
    weightedJump m d = (((m+1) % 2^d : Nat) : Int) - ((m % 2^d : Nat) : Int) := by
  induction d with
  | zero => simp [weightedJump]
  | succ d ih =>
    rw [weightedJump, ih, Nat.mod_pow_succ, Nat.mod_pow_succ (x := m)]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 by rfl, bitJump, Int.mul_sub]
    omega

/-- Exactly the all-ones reading precedes a full reset. -/
theorem mersenne_before_reset (m d : Nat) :
    m % 2^d = 2^d - 1 ↔ 2^d ∣ m + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod m (2^d) 1]
  have lt := Nat.mod_lt m (Nat.two_pow_pos d)
  by_cases h : m % 2^d + 1 = 2^d
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : m % 2^d + 1 < 2^d)]
    omega

/-- The measured counter rises by one except at a multiple of 2^d.
There the drop has magnitude 2^d−1, irrespective of primality. -/
theorem weightedJump_reset (m d : Nat) :
    weightedJump m d = if 2^d ∣ m+1 then 1 - (2 : Int)^d else 1 := by
  rw [weightedJump_mod]
  have lt := Nat.mod_lt m (Nat.two_pow_pos d)
  split
  next h =>
    rw [Nat.mod_eq_zero_of_dvd h, (mersenne_before_reset m d).mpr h,
      show (2 : Int)^d = ((2^d : Nat) : Int) from (Int.natCast_pow 2 d).symm]
    omega
  next h =>
    have below := mt (mersenne_before_reset m d).mp h
    rw [← Nat.mod_add_mod m (2^d) 1, Nat.mod_eq_of_lt (by omega : m % 2^d + 1 < 2^d)]
    omega

/-- A terminal pair with all earlier coordinates zero. -/
def admissible (m a b : Int) : Prop := m ∣ a + b

/-- Squared length in the diagonal class metric. -/
def energy (w r a b : Int) : Int := w * a^2 + r * b^2

private theorem unit_square (x : Int) (hx : x ≠ 0) : 1 ≤ x^2 := by
  by_cases hp : 0 < x
  · have h := Int.mul_pos hp hp
    rw [show x^2 = x * x by grind]
    omega
  · have hn : 0 < -x := by omega
    have h := Int.mul_pos hn hn
    rw [show x^2 = (-x) * (-x) by grind]
    omega

private theorem multiple_square (m x : Int) (hx : x ≠ 0) (h : m ∣ x) :
    m^2 ≤ x^2 := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := by intro e; simp [e] at hx
  have hm : 0 ≤ m^2 := by
    by_cases hz : m = 0
    · simp [hz]
    · have := unit_square m hz
      omega
  have bound := Int.mul_le_mul_of_nonneg_left (unit_square t ht) hm
  rw [Int.mul_one] at bound
  exact Int.le_trans bound (Int.le_of_eq (by grind))

/-- If both coordinates occur they cost at least w+r. A single
coordinate must be a nonzero multiple of the modulus. -/
theorem pair_lower_bound (m w r a b : Int) (hr : 0 < r) (hw : r ≤ w)
    (h : admissible m a b) (hne : a ≠ 0 ∨ b ≠ 0) :
    min (w + r) (r * m^2) ≤ energy w r a b := by
  unfold admissible at h
  unfold energy
  by_cases ha : a = 0
  · subst a
    simp at h hne ⊢
    exact Int.le_trans (Int.min_le_right _ _)
      (Int.mul_le_mul_of_nonneg_left (multiple_square m b hne h) (by omega))
  by_cases hb : b = 0
  · subst b
    simp at h ⊢
    have h₁ := Int.mul_le_mul_of_nonneg_left (multiple_square m a ha h) (Int.le_of_lt hr)
    have h₂ := Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ a^2 from
      Int.le_trans (by decide : (0 : Int) ≤ 1) (unit_square a ha))
    exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans h₁ h₂)
  have he := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (unit_square a ha)
    (show 0 ≤ w by omega)) (Int.mul_le_mul_of_nonneg_left (unit_square b hb)
    (Int.le_of_lt hr))
  rw [Int.mul_one, Int.mul_one] at he
  exact Int.le_trans (Int.min_le_left _ _) he

/-- The contrast and the pure tail attain the two candidates.
Together with the lower bound this certifies the exact minimum. -/
theorem pair_witnesses (m w r : Int) (hm : 0 < m) :
    (admissible m 1 (-1) ∧ energy w r 1 (-1) = w + r) ∧
    (admissible m 0 m ∧ m ≠ 0 ∧ energy w r 0 m = r * m^2) := by
  simp [admissible, energy, Int.ne_of_gt hm]

private theorem square_mono (x y : Int) (hx : 0 ≤ x) (h : x ≤ y) :
    x^2 ≤ y^2 := by
  rw [show x^2 = x * x by grind, show y^2 = y * y by grind]
  exact Int.mul_le_mul h h hx (by omega)

/-- The line test on the terminal pair, in squared units. The right
side separates the two ways the determinant comparison can fail. -/
theorem pair_test_iff (m w r : Int) (hm : 0 < m) (hr : 0 < r) (hw : r ≤ w) :
    (∀ a b : Int, admissible m a b → (a ≠ 0 ∨ b ≠ 0) →
      w * (r * m^2) ≤ (energy w r a b)^2) ↔
    w ≤ r * m^2 ∧ w * (r * m^2) ≤ (w + r)^2 := by
  have ht : 0 < r * m^2 := Int.mul_pos hr (Int.pow_pos hm)
  constructor
  · intro test
    obtain ⟨⟨hc, ec⟩, ⟨hp, hn, ep⟩⟩ := pair_witnesses m w r hm
    have line := test 1 (-1) hc (Or.inl (by decide))
    have tail := test 0 m hp (Or.inr hn)
    rw [ec] at line
    rw [ep, show (r * m^2)^2 = (r * m^2) * (r * m^2) by grind] at tail
    exact ⟨Int.le_of_mul_le_mul_right tail ht, line⟩
  · rintro ⟨h₁, h₂⟩ a b h hn
    have bound := pair_lower_bound m w r a b hr hw h hn
    rcases Int.le_total (w + r) (r * m^2) with hc | hp
    · rw [Int.min_eq_left hc] at bound
      exact Int.le_trans h₂ (square_mono _ _ (by omega) bound)
    · rw [Int.min_eq_right hp] at bound
      have tail := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt ht)
      rw [show (r * m^2) * (r * m^2) = (r * m^2)^2 by grind] at tail
      exact Int.le_trans tail (square_mono _ _ (Int.le_of_lt ht) bound)

/-- At the final level, only the upper bound on the weight ratio remains. -/
theorem parity_test_iff (w r : Int) (hr : 0 < r) (hw : r ≤ w) :
    (∀ a b : Int, admissible 2 a b → (a ≠ 0 ∨ b ≠ 0) →
      w * (r * 2^2) ≤ (energy w r a b)^2) ↔ w ≤ 4*r := by
  rw [pair_test_iff 2 w r (by decide) hr hw]
  have h : 0 ≤ (w-r)^2 := by
    by_cases hz : w-r = 0
    · simp [hz]
    · have := unit_square (w-r) hz
      omega
  have he : (w+r)^2 = w * (r * 2^2) + (w-r)^2 := by grind
  have hm : r * 2^2 = 4*r := by grind
  omega

/-- Divide the congruence by two. The prefix contains the contributions
from earlier classes with their coefficients already halved. -/
theorem compress_iff (m pre a b : Int) :
    2 * m ∣ 2 * pre + a + b ↔
      ∃ z : Int, a + b = 2 * z ∧ m ∣ pre + z := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Int.mul_assoc] at ht
    exact ⟨m*t - pre, by omega, t, by omega⟩
  · rintro ⟨z, hz, t, ht⟩
    refine ⟨t, ?_⟩
    rw [Int.mul_assoc]
    omega

/-- The dyadic prefix (Horner form) before adding the last coordinate. -/
def weighted (xs : List Int) : Int := xs.foldl (fun s x => 2*s + x) 0

/-- One step on the full congruence, with an arbitrary list of earlier
class values. The level is the number of prefix values before a and b. -/
theorem dyadic_compress (xs : List Int) (a b : Int) :
    (2 : Int)^(xs.length + 1) ∣ weighted (xs ++ [a]) + b ↔
      ∃ z : Int, a + b = 2*z ∧ (2 : Int)^xs.length ∣ weighted xs + z := by
  rw [Int.pow_succ, Int.mul_comm _ 2]
  have he : weighted (xs ++ [a]) = 2 * weighted xs + a := by
    simp [weighted, List.foldl_append]
  rw [he]
  exact compress_iff _ _ _ _

/-- The integral span of the jump columns in recursive coordinates.
The list contains all class values except the final one. At depth zero
the constant signal gives any integer. Going one level deeper duplicates
the last value of every old column and adjoins the contrast (1,-1)
supported on that new pair, with arbitrary integer coefficient t. -/
inductive JumpSpan : List Int → Int → Prop where
  | constant (z : Int) : JumpSpan [] z
  | extend {xs : List Int} {z : Int} (t : Int) (old : JumpSpan xs z) :
      JumpSpan (xs ++ [z+t]) (z-t)

/-- Eliminate contrasts to read the single necessary dyadic congruence. -/
theorem JumpSpan.congruence {xs : List Int} {b : Int} (h : JumpSpan xs b) :
    (2 : Int)^xs.length ∣ weighted xs + b := by
  induction h with
  | constant z => exact Int.one_dvd _
  | @extend xs z t _ ih =>
    rw [List.length_append, List.length_singleton]
    exact (dyadic_compress xs (z+t) (z-t)).mpr ⟨z, by omega, ih⟩

/-- The congruence also suffices at every depth. Compress the last two
values to their half-sum and restore them with the missing contrast. -/
theorem jump_span_iff (xs : List Int) (b : Int) :
    JumpSpan xs b ↔ (2 : Int)^xs.length ∣ weighted xs + b := by
  refine ⟨JumpSpan.congruence, ?_⟩
  suffices lift : ∀ (ys : List Int) (c : Int),
      (2 : Int)^ys.reverse.length ∣ weighted ys.reverse + c → JumpSpan ys.reverse c by
    simpa using lift xs.reverse b
  intro ys
  induction ys with
  | nil => exact fun c _ => JumpSpan.constant c
  | cons a ys ih =>
    intro c h
    rw [List.reverse_cons, List.length_append, List.length_singleton] at h
    obtain ⟨z, hz, hpre⟩ := (dyadic_compress ys.reverse a c).mp h
    have hg := JumpSpan.extend (a-z) (ih z hpre)
    rw [show z + (a-z) = a by omega, show z - (a-z) = c by omega] at hg
    rw [List.reverse_cons]
    exact hg

/-- Each compressed coordinate has a diagonal lift. -/
theorem diagonal_lift (m pre z : Int) (h : m ∣ pre + z) :
    2*m ∣ 2*pre + z + z := by
  exact (compress_iff m pre z z).mpr ⟨z, by omega, h⟩

/-- The kernel of compression is precisely the integral contrast line. -/
theorem contrast_kernel (a b : Int) :
    a + b = 0 ↔ ∃ t : Int, a = t ∧ b = -t := by
  constructor
  · intro h
    exact ⟨a, rfl, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    omega

/-- Completing the square gives the projected weight 4wr/(w+r)
for the compressed coordinate z after dividing by w+r. -/
theorem schur_identity (w r a b z : Int) (hz : a + b = 2 * z) :
    (w + r) * energy w r a b = (w*a - r*b)^2 + 4*w*r*z^2 := by
  unfold energy
  have he : b = 2*z - a := by omega
  rw [he]
  grind

/-- Compression gives the original sum of the two weights exactly for
an equal split. Clear the denominator w+r, positive for class weights. -/
theorem compression_equal_iff (w r : Int) :
    4*w*r = (w+r)*(w+r) ↔ w = r := by
  have he : (w+r)*(w+r) = 4*w*r + (w-r)*(w-r) := by grind
  constructor
  · intro h
    have hz : (w-r)*(w-r) = 0 := by omega
    rw [Int.mul_eq_zero] at hz
    omega
  · intro h
    simp [h] at he ⊢
    exact he.symm

/-- On a positive cofactor take the value of its first odd quotient.
The final value b covers all multiples of 2^xs.length. -/
def classReading : List Int → Int → Nat → Int
  | [], b, _ => b
  | x :: xs, b, k => if k % 2 = 1 then x else classReading xs b (k / 2)

/-- Sum the readings at cofactors 1 through n, including both endpoints. -/
def cofactorSum (xs : List Int) (b : Int) : Nat → Int
  | 0 => 0
  | n+1 => cofactorSum xs b n + classReading xs b (n+1)

private theorem sum_pairs (x : Int) (xs : List Int) (b : Int) (n : Nat) :
    cofactorSum (x :: xs) b (n*2) = (n : Int)*x + cofactorSum xs b n := by
  induction n with
  | zero => simp [cofactorSum]
  | succ n ih =>
    rw [show (n+1)*2 = n*2+1+1 by omega, cofactorSum, cofactorSum, ih,
        cofactorSum]
    simp only [classReading, show (n*2+1)%2 = 1 by omega,
      show (n*2+1+1)%2 = 0 by omega, Nat.zero_ne_one, ↓reduceIte, show (n*2+1+1)/2 = n+1 by omega,
      Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem weighted_cons (x : Int) (xs : List Int) :
    weighted (x :: xs) = (2 : Int)^xs.length * x + weighted xs := by
  suffices h : ∀ ys : List Int, weighted (x :: ys.reverse) =
      (2 : Int)^ys.reverse.length * x + weighted ys.reverse by
    simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => simp [weighted]
  | cons y ys ih =>
    rw [List.reverse_cons, ← List.cons_append, List.length_append, List.length_singleton, Int.pow_succ]
    have step (zs : List Int) : weighted (zs ++ [y]) = 2*weighted zs + y := by
      simp [weighted, List.foldl_append]
    rw [step, step, ih]
    grind

/-- A complete cofactor period gives exactly the sum in the congruence. -/
theorem period_sum (xs : List Int) (b : Int) :
    cofactorSum xs b (2^xs.length) = weighted xs + b := by
  induction xs with
  | nil => simp [cofactorSum, classReading, weighted]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, sum_pairs, ih, weighted_cons]
    simp [Int.add_assoc]

/-- Class values lie in the jump span precisely when their mean over
one complete cofactor period is integral. -/
theorem integral_period_mean_iff (xs : List Int) (b : Int) :
    JumpSpan xs b ↔ (2 : Int)^xs.length ∣ cofactorSum xs b (2^xs.length) := by
  rw [period_sum, jump_span_iff]

/-- The multiples of the final class indicator in the span are exactly
those divisible by the period. Its class has order 2^d in the quotient. -/
theorem final_indicator_iff (d : Nat) (t : Int) :
    JumpSpan (List.replicate d 0) t ↔ (2 : Int)^d ∣ t := by
  have hz : weighted (List.replicate d 0) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, weighted_cons, ih]
  rw [jump_span_iff, hz, Int.zero_add, List.length_replicate]

/-- Reciprocal of the effective weight. The list stores w₁,...,w_{d-1}
in order and the last argument is the uncompressed terminal weight. -/
def inverseTail : List Rat → Rat → Rat
  | [], t => 1/t
  | x :: xs, t => (1/x + inverseTail xs t)/4

/-- Final parity ratio, including hypothetical projections. -/
def pairRatio (w : Rat) (xs : List Rat) (t : Rat) := w * inverseTail xs t

theorem refinement_difference (w : Rat) (xs : List Rat) (a b : Rat)
    (ha : 0 < a) (hb : 0 < b) :
    4^(xs.length + 1) * a * b * (a+b) *
      (pairRatio w (xs ++ [a]) b - pairRatio w xs (a+b)) = w * (a-b)^2 := by
  induction xs with
  | nil =>
    simp only [pairRatio, inverseTail, List.nil_append, List.length_nil, Nat.zero_add, Rat.pow_one]
    have h₁ := Rat.div_mul_cancel (a := 1) (b := a) (by grind)
    have h₂ := Rat.div_mul_cancel (a := 1) (b := b) (by grind)
    have h₃ := Rat.div_mul_cancel (a := 1) (b := a+b) (by grind)
    have h₄ := Rat.div_mul_cancel (a := 1/a+1/b) (b := 4) (by decide)
    grind
  | cons x xs ih =>
    simp only [pairRatio, List.cons_append, List.length_cons, inverseTail] at *
    rw [Rat.pow_succ]
    have hl := Rat.div_mul_cancel (a := 1/x + inverseTail (xs ++ [a]) b) (b := 4) (by decide)
    have hr := Rat.div_mul_cancel (a := 1/x + inverseTail xs (a+b)) (b := 4) (by decide)
    grind

/-- For positive counts the ratio cannot decrease under a refinement.
It stays fixed exactly for a balanced split. -/
theorem refinement_order (w : Rat) (xs : List Rat) (a b : Rat)
    (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    pairRatio w xs (a+b) ≤ pairRatio w (xs ++ [a]) b ∧
    (pairRatio w xs (a+b) = pairRatio w (xs ++ [a]) b ↔ a = b) := by
  have h := refinement_difference w xs a b ha hb
  have hp : 0 < (4 : Rat)^(xs.length + 1) * a * b * (a+b) :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (by decide)) ha) hb) (by grind)
  have he : (a-b)^2 = (a-b)*(a-b) := by grind
  by_cases hab : a = b
  · have eq : pairRatio w (xs ++ [a]) b - pairRatio w xs (a+b) = 0 := by
      rw [he, show a-b = 0 by grind] at h
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_eq_zero] at h
      exact h.resolve_left (fun hzero => by rw [hzero] at hp; exact (by grind))
    grind
  · have hs : 0 < (a-b)^2 := by
      by_cases hlt : a < b
      · rw [show (a-b)^2 = (b-a)*(b-a) by grind]
        exact Rat.mul_pos (by grind) (by grind)
      · rw [he]
        exact Rat.mul_pos (by grind) (by grind)
    have hpos := (Rat.mul_pos_iff_of_pos_left hp).mp (h.symm ▸ Rat.mul_pos hw hs :
        0 < (4 : Rat)^(xs.length + 1) * a * b * (a+b) *
        (pairRatio w (xs ++ [a]) b - pairRatio w xs (a+b)))
    grind

end Sieve.RootTower
