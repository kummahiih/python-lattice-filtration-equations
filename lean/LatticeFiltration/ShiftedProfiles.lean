import LatticeFiltration.LocalDegrees

/-! CCXVII supplement. The shift t corresponds to replacing the second
lattice by p^(-t) times that lattice. This file works entirely with the
integer exponents. The interpretation of the resulting profiles by Smith
bases and the nonnegativity of the geometric defects are written arguments. -/
namespace LatticeFiltration.ShiftedProfiles

open LocalDegrees

/-- Each exponent strictly below the cut contributes its distance to it. -/
def profile (a : Nat → Int) (n : Nat) (t : Int) : Int :=
  prefixSum (fun i => max 0 (t - a i)) n

def multiplicity (a : Nat → Int) (n : Nat) (t : Int) : Int :=
  prefixSum (fun i => if a i = t then 1 else 0) n

def squares (a : Nat → Int) (n : Nat) : Int :=
  prefixSum (fun i => a i * a i) n

/-- The profile recovers the multiplicity at each integer, even when
the exponents have repetitions or are negative. -/
theorem second_difference (a : Nat → Int) (n : Nat) (t : Int) :
    profile a n (t+1) - 2 * profile a n t + profile a n (t-1) =
      multiplicity a n t := by
  unfold profile multiplicity
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum]
    split <;> omega

private theorem prefix_add (a b : Nat → Int) (n : Nat) :
    prefixSum (fun i => a i + b i) n = prefixSum a n + prefixSum b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum, ih]; omega

/-- Twice a triangular number, clipped at zero. -/
private def triangle (u : Int) : Int := max 0 u * (max 0 u - 1)

private theorem triangle_step (u : Int) :
    triangle (u+1) = triangle u + 2 * max 0 u := by
  unfold triangle
  by_cases h : 0 ≤ u
  · rw [Int.max_eq_right h, Int.max_eq_right (show 0 ≤ u+1 by omega)]
    grind
  · rw [Int.max_eq_left (show u ≤ 0 by omega), Int.max_eq_left (show u+1 ≤ 0 by omega)]
    decide

private theorem ramp_sum (lo x : Int) (k : Nat) (h : lo ≤ x) :
    2 * prefixSum (fun j => max 0 (lo + (j : Int) - x)) k =
      triangle (lo + (k : Int) - x) := by
  induction k with
  | zero =>
    simp only [prefixSum, Int.ofNat_zero, Int.add_zero, triangle,
      Int.max_eq_left (show lo - x ≤ 0 by omega)]
    decide
  | succ k ih =>
    rw [prefixSum, Int.mul_add, ih, show lo + ((k+1 : Nat) : Int) - x =
      lo + (k : Int) - x + 1 by omega, triangle_step]

private theorem profile_sum (a : Nat → Int) (n : Nat) (lo : Int) (k : Nat)
    (bounds : ∀ i, i < n → lo ≤ a i ∧ a i ≤ lo + (k : Int)) :
    2 * prefixSum (fun j => profile a n (lo + j)) k =
      (lo + (k : Int)) * (lo + (k : Int) - 1) * (n : Int) +
      (1 - 2 * (lo + (k : Int))) * prefixSum a n + squares a n := by
  induction n with
  | zero =>
    suffices prefixSum (fun _ => 0) k = 0 by simp [profile, squares, prefixSum, this]
    induction k with
    | zero => rfl
    | succ k ih => simp [prefixSum, ih]
  | succ n ih =>
    have prev := ih (fun i hi => bounds i (by omega))
    obtain ⟨hl,hu⟩ := bounds n (by omega)
    have step (t : Int) : profile a (n+1) t = profile a n t + max 0 (t - a n) := rfl
    simp only [step]
    rw [prefix_add, Int.mul_add, prev, ramp_sum lo (a n) k hl, triangle,
      Int.max_eq_right (show 0 ≤ lo + (k : Int) - a n by omega)]
    simp only [squares, prefixSum, Int.natCast_add, Int.ofNat_one]
    grind

/-- Twice the signed area between equal-rank, equal-sum profiles is
the difference of the sums of squared exponents. The sum uses the
half-open window [lo, lo+k), and exponents at either endpoint are allowed. -/
theorem square_gap (a b : Nat → Int) (n : Nat) (lo : Int) (k : Nat)
    (ha : ∀ i, i < n → lo ≤ a i ∧ a i ≤ lo + (k : Int))
    (hb : ∀ i, i < n → lo ≤ b i ∧ b i ≤ lo + (k : Int))
    (hs : prefixSum a n = prefixSum b n) :
    2 * prefixSum (fun j => profile a n (lo + j) - profile b n (lo + j)) k =
      squares a n - squares b n := by
  rw [prefix_sub, degreeChange, Int.mul_sub, profile_sum a n lo k ha,
    profile_sum b n lo k hb, hs]
  omega

private theorem nonnegative_sum (d : Nat → Int) (k : Nat)
    (h : ∀ j, j < k → 0 ≤ d j) :
    0 ≤ prefixSum d k ∧ (prefixSum d k = 0 ↔ ∀ j, j < k → d j = 0) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    obtain ⟨le,eq⟩ := ih (fun j hj => h j (by omega))
    have last := h k (by omega)
    rw [prefixSum]
    refine ⟨by omega, ?_⟩
    constructor
    · intro hz j hj
      by_cases hjk : j < k
      · exact eq.mp (by omega) j hjk
      · have : j = k := by omega
        rw [this, show d k = 0 by omega]
    · intro hz
      have := eq.mpr (fun j hj => hz j (by omega))
      have := hz k (by omega)
      omega

private theorem below (a : Nat → Int) (n : Nat) (t : Int)
    (h : ∀ i, i < n → t ≤ a i) : profile a n t = 0 := by
  unfold profile
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n (by omega)
    rw [prefixSum, ih (fun i hi => h i (by omega))]
    omega

private theorem above (a : Nat → Int) (n : Nat) (t : Int)
    (h : ∀ i, i < n → a i ≤ t) : profile a n t = t * (n : Int) - prefixSum a n := by
  unfold profile
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have := h n (by omega)
    rw [prefixSum, ih (fun i hi => h i (by omega)), prefixSum,
      Int.max_eq_right (show 0 ≤ t - a n by omega)]
    simp only [Int.natCast_add, Int.ofNat_one]
    grind

/-- Under pointwise dominance, equality of a single quadratic statistic
forces equality at every integer cut. Dominance need only be supplied
inside the finite window, since both tails are determined. -/
theorem square_rigidity (a b : Nat → Int) (n : Nat) (lo : Int) (k : Nat)
    (ha : ∀ i, i < n → lo ≤ a i ∧ a i ≤ lo + (k : Int))
    (hb : ∀ i, i < n → lo ≤ b i ∧ b i ≤ lo + (k : Int))
    (hs : prefixSum a n = prefixSum b n)
    (dom : ∀ j : Nat, j < k → profile b n (lo + j) ≤ profile a n (lo + j)) :
    squares b n ≤ squares a n ∧
      (squares a n = squares b n ↔ ∀ t : Int, profile a n t = profile b n t) := by
  have gap := square_gap a b n lo k ha hb hs
  obtain ⟨nonneg,zero⟩ := nonnegative_sum
    (fun j => profile a n (lo + j) - profile b n (lo + j)) k
    (fun j hj => by have := dom j hj; omega)
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq t
    by_cases h : t < lo
    · rw [below a n t (fun i hi => by have := ha i hi; omega),
          below b n t (fun i hi => by have := hb i hi; omega)]
    by_cases h' : lo + (k : Int) ≤ t
    · rw [above a n t (fun i hi => by have := ha i hi; omega),
          above b n t (fun i hi => by have := hb i hi; omega), hs]
    have e := zero.mp (by omega) (t - lo).toNat (by omega)
    rw [show lo + ((t - lo).toNat : Int) = t by omega] at e
    omega
  · intro eq
    have := zero.mpr (fun j _ => by rw [eq, Int.sub_self])
    omega

end LatticeFiltration.ShiftedProfiles
