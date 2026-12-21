import Std.Tactic

/-!
Arithmetic of the last two classes in a dyadic jump lattice. Weights are
integers after a common denominator is cleared. The window count bounds
and the passage from these local identities to the canonical filtration
are separate mathematical arguments.
-/
namespace Sieve.RootTower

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

end Sieve.RootTower
