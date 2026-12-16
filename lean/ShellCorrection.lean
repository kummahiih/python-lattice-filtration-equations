import Std

/-! A position holds an entire symbol, for instance two signed integers.
The error site is unknown. A clean record may use any exceptional site. -/
namespace ShellCorrection

variable {X I Y : Type} (F : X → I → Y)

/-- Unique explanation of each record under at most one substitution. -/
def corrects : Prop :=
  ∀ (x y : X) (z : I → Y) (i j : I), (∀ k, k ≠ i → F x k = z k) →
    (∀ k, k ≠ j → F y k = z k) → x = y

/-- Coincident sites also cover a single erasure. -/
def twoErasures : Prop :=
  ∀ (x y : X) (i j : I), (∀ k, k ≠ i → k ≠ j → F x k = F y k) → x = y

theorem correction_iff : corrects F ↔ twoErasures F := by
  classical
  constructor
  · intro h x y i j same
    let z := fun k => if k = i then F y k else F x k
    apply h x y z i j
    · intro k hi
      simp [z, hi]
    · intro k hj
      by_cases hi : k = i
      · simp [z, hi]
      · simp [z, hi, same k hi hj]
  · intro h x y z i j left right
    apply h x y i j
    intro k hi hj
    exact (left k hi).trans (right k hj).symm

/-- A nonzero residual modulo a divisor, or a nonzero exact
residual when d is zero, rules out every lift. -/
theorem obstruction (L : (I → Y) → Int) (d : Int) (z : I → Y)
    (valid : ∀ x, d ∣ L (F x)) (bad : ¬ d ∣ L z) :
    ¬ ∃ x, F x = z := by
  rintro ⟨x, rfl⟩
  exact bad (valid x)

/-- A pair of missing data with one separating check and one unit
pivot can be restored over the integers, including negative signs. -/
theorem triangular (a b c u v : Int)
    (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1) :
    ∃ x y : Int, a*x = u ∧ b*x+c*y = v := by
  have inv (s w : Int) (h : s = 1 ∨ s = -1) : s*(s*w) = w := by
    rcases h with rfl | rfl <;> simp
  refine ⟨a*u, c*(v-b*(a*u)), inv a u ha, ?_⟩
  rw [inv c _ hc]
  omega

/-- Coordinates of a bottom row after undoing the two anchor rows
in the complementary block. The two tail sums are grouped by anchor. -/
theorem anchors (b₁ b₂ tail₁ tail₂ : Int) :
    let q₁ := b₂ - tail₁ - tail₂
    let q₂ := b₁ - tail₁ - tail₂
    q₂ + tail₁ + tail₂ = b₁ ∧ q₁ + tail₁ + tail₂ = b₂ := by
  dsimp
  omega

/-- Two nonparallel labels cannot both explain a single-channel
syndrome if their directions are different. -/
theorem distinct_lines (a b c d x y : Int)
    (different : a*d-b*c ≠ 0) (first : a*x = c*y)
    (second : b*x = d*y) : x = 0 := by
  have zero : (a*d-b*c)*x = 0 := by
    calc
      _ = d*(a*x)-c*(b*x) := by grind
      _ = 0 := by rw [first, second]; grind
  exact Int.eq_of_mul_eq_mul_left different (by simpa using zero :
    (a*d-b*c)*x = (a*d-b*c)*0)

/-- Each column in a new triple inherits one previous label. -/
theorem propagate (x y z : Int) (zero : x+y+z = 0) :
    -(y+z) = x ∧ -(x+z) = y ∧ -(-z) = z ∧ -x-y = z := by
  omega

def area (x y : Int × Int) := x.1*y.2 - x.2*y.1

def step (p q : Int × Int) (t : Int) : Int × Int :=
  (p.1 + t*q.1, p.2 + t*q.2)

/-- The determinant test for distinct lines in different families
has only four coefficients, irrespective of how many triples we add. -/
theorem area_step (p q r s : Int × Int) (t u : Int) :
    area (step p q t) (step r s u) =
    area p r + t * area q r + u * area p s + t*u * area q s := by
  simp only [area, step]
  grind

theorem positive_area (a b c d t u : Int)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < a + t*b + u*c + t*u*d := by
  have h₁ := Int.mul_nonneg ht hb
  have h₂ := Int.mul_nonneg hu hc
  have h₃ := Int.mul_nonneg (Int.mul_nonneg ht hu) hd
  omega

theorem same_family (p q : Int × Int) (t u : Int) (h : area p q ≠ 0)
    (eq : area (step p q t) (step p q u) = 0) : t = u := by
  have he : area p q * t = area p q * u := by
    simp only [area, step] at eq ⊢
    grind
  exact Int.eq_of_mul_eq_mul_left h he

/-- Recover inputs using the two leading coordinates of the
complementary top block and the sum of the remaining coordinates. -/
theorem top_inverse (x y z : Int) : (x+y)-(x+y-z) = z := by
  omega

end ShellCorrection
