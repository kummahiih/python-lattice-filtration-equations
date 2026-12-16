import Std

/-! CLXXVII–CLXXX. Opposite weights and complementary observations.
The two operators can have any row sets. Injectivity uses only their
compatibility with doubling. No rank or normal form computations here. -/
namespace QuarterShell

variable {ι ρ : Type}

def total (a b : ι → Int) (i : ι) := a i + b i
def contrast (a b : ι → Int) (i : ι) := a i - b i

variable (R I : (ι → Int) → ρ → Int)

/-- Characterize the records even when either channel is singular. -/
theorem attainable (x y : ρ → Int) :
    (∃ a b, R (total a b) = x ∧ I (contrast a b) = y) ↔
    ∃ s d, R s = x ∧ I d = y ∧ ∀ i, s i % 2 = d i % 2 := by
  constructor
  · rintro ⟨a, b, hr, hi⟩
    refine ⟨total a b, contrast a b, hr, hi, ?_⟩
    intro i
    unfold total contrast
    omega
  · rintro ⟨s, d, hr, hi, hp⟩
    let a := fun i => (s i + d i) / 2
    let b := fun i => (s i - d i) / 2
    have hs : total a b = s := by
      funext i
      have := hp i
      simp only [total, a, b]
      omega
    have hd : contrast a b = d := by
      funext i
      have := hp i
      simp only [contrast, a, b]
      omega
    exact ⟨a, b, by rw [hs, hr], by rw [hd, hi]⟩

def separates (T : (ι → Int) → ρ → Int) :=
  ∀ s t, T s = T t → s = t

def doubles (T : (ι → Int) → ρ → Int) :=
  ∀ s, T (fun i => 2 * s i) = fun j => 2 * T s j

/-- Restriction to pairs of equal parity cannot hide a failure of
injectivity. Use symmetric or antisymmetric integer weights. -/
theorem recovery (hr : doubles R) (hi : doubles I) :
    (∀ a b c d, R (total a b) = R (total c d) →
      I (contrast a b) = I (contrast c d) → a = c ∧ b = d) ↔
    separates R ∧ separates I := by
  have twice (s : ι → Int) : total s s = fun i => 2 * s i := by
    funext i
    unfold total
    omega
  have diff (s : ι → Int) :
      contrast s (fun i => -s i) = fun i => 2 * s i := by
    funext i
    change s i - (-s i) = 2 * s i
    omega
  constructor
  · intro h
    constructor
    · intro s t e
      have hz : contrast s s = contrast t t := by
        funext i
        simp [contrast]
      exact (h s s t t (by rw [twice s, twice t, hr s, hr t, e]) (by rw [hz])).1
    · intro s t e
      have hz : total s (fun i => -s i) = total t (fun i => -t i) := by
        funext i
        change s i + (-s i) = t i + (-t i)
        omega
      exact (h s (fun i => -s i) t (fun i => -t i)
        (by rw [hz]) (by rw [diff s, diff t, hi s, hi t, e])).1
  · rintro ⟨hs, hd⟩ a b c d e f
    have s := hs _ _ e
    have t := hd _ _ f
    have both (i : ι) : a i = c i ∧ b i = d i := by
      have hsi := congrFun s i
      have hti := congrFun t i
      simp only [total, contrast] at hsi hti
      omega
    exact ⟨funext (fun i => (both i).1), funext (fun i => (both i).2)⟩

/-- In a complementary column the two signed sums together have the
parity of the number of entries, including negative signs. -/
theorem column (xs : List (Int × Int))
    (h : ∀ p ∈ xs, p.1 + p.2 = 1 ∨ p.1 + p.2 = -1) :
    ((xs.map Prod.fst).sum + (xs.map Prod.snd).sum) % 2 =
    (xs.length : Int) % 2 := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.forall_mem_cons] at h
    have hp := h.1
    have ht := ih h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
    omega

/-- Given a signed sum relation with a unit coefficient, one erased
reading is determined. Other terms have been gathered into r. -/
theorem erased (c x y r : Int) (hc : c = 1 ∨ c = -1)
    (hx : c*x + r = 0) (hy : c*y + r = 0) : x = y := by
  rcases hc with rfl | rfl <;> omega

/-- In the even-dimensional construction two deletions instead
require an even residual in one channel. -/
theorem exceptional (r : Int) : (∃ x : Int, 2*x+r = 0) ↔ r % 2 = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    omega
  · intro h
    exact ⟨-(r/2), by omega⟩

/-- Extend a linear relation by two coefficients equal to one. The
two added readings cancel their contributions on all old columns. -/
theorem extend_relation (r u v w : Int) (h : r = -(v+w)) :
    r + (u+v) + (-u+w) = 0 := by
  omega

/-- In the optimal square case, modulo two the other half of a record
is obtained by adding the same bit to each entry. An even number of
selected coordinates makes this transformation an involution. -/
theorem flip_twice (x bit count : Int) (h : count % 2 = 0) :
    (x + bit + (bit + count*bit)) % 2 = x % 2 := by
  have he : count = 2*(count/2) := by omega
  have ht : count*bit = 2*((count/2)*bit) := by
    rw [← Int.mul_assoc, ← he]
  omega

/-- Shortening to r real and s imaginary coordinates leaves k binary
dimensions. These two hypotheses follow from injective projections. -/
theorem half_rate (r s k : Nat) (left : k ≤ r) (right : k ≤ s) :
    r+s ≤ 2*(r+s-k) := by
  omega

/-- Split assignments on the selected coordinates by parity.
Adding a coordinate with two possible weights evolves the even and odd
parts by the sum and difference rules. -/
theorem parity_step (a b e o : Int) :
    (a*e+b*o) + (a*o+b*e) = (a+b)*(e+o) ∧
    (a*e+b*o) - (a*o+b*e) = (a-b)*(e-o) := by
  constructor <;> grind

/-- Polynomial identities for the rank-sixteen comparison. Substitution
of formal power series is done separately in the written argument. -/
theorem three_squares (e o : Int) :
    (e^2+o^2)^2 = (e^2-o^2)^2 + (2*e*o)^2 := by
  grind

theorem rank_sixteen (x y : Int) :
    2*((x+y)^4 + x^4 + y^4) = ((x+y)^2 + x^2 + y^2)^2 := by
  grind

/-- In both rank-sixteen root sets the second moment is 60 times
the identity. Given the counts of collinear and opposite-sign cases,
the remaining two entries of the positive row are forced. -/
theorem triple_counts (both mixed : Nat)
    (moment : 60 + 2 = 8 + 2*both)
    (marginal : 56 = 1 + 1 + both + mixed) :
    both = 27 ∧ mixed = 27 := by
  omega

/-- Given the four ordered leaf types for the split lattice and the
single type for the joint lattice, the coefficients differ. -/
theorem ordered_stars :
    480 * (720 + 5760 + 5760 + 2880) =
    480 * (2 * 14 * 26 * 6) + 5160960 := by
  decide

end QuarterShell
