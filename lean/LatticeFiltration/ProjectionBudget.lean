import LatticeFiltration.ConditionalOverlap

/-! Rational finite-horizon bounds for the missing dimension. The input
comparison with a compressed operator is an assumption. No choice of
eigenbasis or matrix inequality over the complex numbers is formalized. -/

namespace LatticeFiltration.ProjectionBudget

open ConditionalOverlap

/-- For each pair of indices use the corresponding eigenvalues of I - A
and the squared modulus of the entry of the current missing projection.
Combine both orders, with half the weight on a diagonal entry. -/
structure Pair where
  x : Rat
  y : Rat
  w : Rat
  hx : 0 ≤ x
  hy : 0 ≤ y
  hw : 0 ≤ w

def potential (ps : List Pair) (k : Nat) : Rat :=
  (ps.map fun p => p.w * (p.x ^ k + p.y ^ k)).sum

def compressed (ps : List Pair) (k : Nat) : Rat :=
  (ps.map fun p => p.w * (p.x ^ k * p.y + p.y ^ k * p.x)).sum

private theorem powers {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

theorem rearrange (ps : List Pair) (k : Nat) :
    compressed ps k ≤ potential ps (k+1) := by
  induction ps with
  | nil => simp [potential, compressed]
  | cons p ps ih =>
    have pair : p.x ^ k * p.y + p.y ^ k * p.x ≤ p.x ^ (k+1) + p.y ^ (k+1) := by
      rw [Rat.pow_succ, Rat.pow_succ]
      rcases Rat.le_total (a := p.x) (b := p.y) with h | h
      · have := powers p.hx h k
        have := Rat.mul_nonneg (show 0 ≤ p.y ^ k - p.x ^ k by grind)
          (show 0 ≤ p.y - p.x by grind)
        grind
      · have := powers p.hy h k
        have := Rat.mul_nonneg (show 0 ≤ p.x ^ k - p.y ^ k by grind)
          (show 0 ≤ p.x - p.y by grind)
        grind
    have := Rat.mul_le_mul_of_nonneg_left pair p.hw
    simp only [compressed, potential, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- Each draw satisfies a conditional comparison. The potential depends
on how many draws are left. -/
theorem horizon {S : Type} (K : Kernel S) (ps : S → List Pair)
    (step : ∀ s j, K.step (fun y => potential (ps y) j) s ≤ compressed (ps s) j)
    (s : S) (k : Nat) :
    K.expect k (fun y => potential (ps y) 0) s ≤ potential (ps s) k := by
  induction k generalizing s with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [Kernel.expect]
    exact Rat.le_trans (K.mono ih s 1) (Rat.le_trans (step s k) (rearrange (ps s) k))

def first (xs : List Rat) := xs.sum
def second (xs : List Rat) := (xs.map fun x => x*x).sum
def miss (xs : List Rat) (k : Nat) := (xs.map fun x => (1-x) ^ k).sum

private def slope (b : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => b ^ k + b * slope b k

private theorem slope_nonneg {b : Rat} (hb : 0 ≤ b) (k : Nat) : 0 ≤ slope b k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih => exact Rat.add_nonneg (Rat.pow_nonneg hb) (Rat.mul_nonneg hb ih)

private theorem tangent {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    b ^ k + (a - b) * slope b k ≤ a ^ k := by
  induction k with
  | zero => simp [slope, Rat.pow_zero, Rat.mul_zero, Rat.add_zero]
  | succ k ih =>
    have sq : 0 ≤ (a-b)*(a-b) := by
      rcases Rat.le_total (a := a) (b := b) with h | h
      · have := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b-a by grind)
        grind
      · exact Rat.mul_nonneg (by grind) (by grind)
    have := Rat.mul_nonneg sq (slope_nonneg hb k)
    have := Rat.mul_le_mul_of_nonneg_left ih ha
    rw [slope, Rat.pow_succ, Rat.pow_succ]
    grind

private theorem difference (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    {q : Rat} (hq : q ≤ 1) (k : Nat) :
    first xs * (1-q)^k + (q * first xs - second xs) * slope (1-q) k ≤
      miss xs k - miss xs (k+1) := by
  induction xs with
  | nil => simp [first, second, miss]; grind
  | cons x xs ih =>
    have ⟨lo, hi⟩ := h x (by simp)
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have head := Rat.mul_le_mul_of_nonneg_left
      (tangent (show 0 ≤ 1-x by grind) (show 0 ≤ 1-q by grind) k) lo
    simp only [first, second, miss, List.map_cons, List.sum_cons] at tail ⊢
    rw [Rat.pow_succ]
    grind

/-- If q bounds the ratio of the second moment to the first, the
two moments control the sum of residual powers. No division at q = 0. -/
theorem two_moments (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    {q : Rat} (hq : 0 ≤ q) (hq' : q ≤ 1) (ratio : second xs ≤ q * first xs) (k : Nat) :
    q * miss xs k + first xs * (1 - (1-q)^k) ≤ q * xs.length := by
  induction k with
  | zero =>
    have start : miss xs 0 = xs.length := by
      clear h ratio
      induction xs with
      | nil => simp [miss]
      | cons x xs ih =>
        simp only [miss, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add,
          Rat.pow_zero] at ih ⊢
        grind
    rw [start, Rat.pow_zero]
    grind
  | succ k ih =>
    have bound := difference xs h hq' k
    have := Rat.mul_nonneg (show 0 ≤ q * first xs - second xs by grind)
      (slope_nonneg (show 0 ≤ 1-q by grind) k)
    have := Rat.mul_le_mul_of_nonneg_left
      (show first xs * (1-q)^k ≤ miss xs k - miss xs (k+1) by grind) hq
    rw [Rat.pow_succ]
    grind

/-- Starting at a state with the given residual trace, some reachable
state attains the two-moment bound on missing dimension. -/
theorem budget {S : Type} (K : Kernel S) (ps : S → List Pair)
    (step : ∀ s j, K.step (fun y => potential (ps y) j) s ≤ compressed (ps s) j)
    (s : S) (k : Nat) (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (start : potential (ps s) k = miss xs k)
    {q : Rat} (hq : 0 ≤ q) (hq' : q ≤ 1) (ratio : second xs ≤ q * first xs) :
    ∃ y, K.Reaches k s y ∧
        q * potential (ps y) 0 + first xs * (1 - (1-q)^k) ≤ q * xs.length := by
  obtain ⟨y, path, le⟩ := K.exists_le_expect (fun z => potential (ps z) 0) s k
  have bound := Rat.le_trans le (horizon K ps step s k)
  rw [start] at bound
  have := Rat.mul_le_mul_of_nonneg_left bound hq
  have := two_moments xs h hq hq' ratio k
  exact ⟨y, path, by grind⟩

/-- Collect the two unrounded factors, scaled mass and decay. -/
theorem link_bound {t : Rat} (h : 0 ≤ t) (u : 1000*t ≤ 1) :
    (1+t)*((1+2*t)*(1+t)+t) ≤ 1+6*t := by
  have sq := Rat.mul_nonneg h h
  have := Rat.mul_nonneg h (show 0 ≤ 1-7*t by grind)
  have := Rat.mul_nonneg sq (show 0 ≤ 1-2*t by grind)
  grind

/-- Finish the second-moment bound with a supplied nonnegative
square root l, a link error e, and the extra mass of the non-open part. -/
theorem mass_bound {l e t other : Rat} (h : 0 ≤ t) (u : 1000*t ≤ 1)
    (hl : 0 ≤ l) (hlink : l*l ≤ (1+t)*((1+2*t)*(1+t)+t))
    (he : 0 ≤ e) (herror : 10*e ≤ t) (hn : other ≤ 2*t*t) :
    (l+e)*(l+e) + other ≤ 1+8*t := by
  have link := link_bound h u
  have small : l ≤ 2 := by
    rcases Rat.le_total (a := l) (b := 2) with h | h
    · exact h
    · have := Rat.mul_nonneg (show 0 ≤ l-2 by grind) hl
      grind
  have := Rat.mul_nonneg he (show 0 ≤ 2-l by grind)
  have := Rat.mul_nonneg he (show 0 ≤ 1-e by grind)
  have := Rat.mul_nonneg h (show 0 ≤ 1-2*t by grind)
  grind

/-- Bound the predicted missed fraction m given the projection
deficit and the tail error, with the denominator already cleared. -/
theorem error_bound {m t : Rat} (h : 0 ≤ t)
    (miss : (1+8*t)*(1+t-m) ≥ (1-4*t)*(1-4*t)) : m ≤ 17*t := by
  rcases Rat.le_total (a := m) (b := 17*t) with low | high
  · exact low
  · have := Rat.mul_nonneg h (show 0 ≤ m by grind)
    have := Rat.mul_nonneg h h
    grind

end LatticeFiltration.ProjectionBudget
