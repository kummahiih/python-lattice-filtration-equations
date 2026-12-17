import Std

/-! Arithmetic and order certificates for the finite divisibility walk.
    The analytic estimates and the interpretation of probability are in the paper. -/
namespace DivisibilityWalk

/-- Coordinate support of the principal filter on labels 1 through N. -/
def Mem (N m i : Nat) : Prop := 0 < i ∧ i ≤ N ∧ m ∣ i

/-- Principal filters reverse divisibility. The witness for necessity is j itself. -/
theorem inclusion {N i j : Nat} (hj : 0 < j) (hN : j ≤ N) :
    (∀ n, Mem N j n → Mem N i n) ↔ i ∣ j := by
  constructor
  · intro h
    exact (h j ⟨hj, hN, Nat.dvd_refl _⟩).2.2
  · intro h n hn
    exact ⟨hn.1, hn.2.1, Nat.dvd_trans h hn.2.2⟩

theorem meet (N i j n : Nat) :
    Mem N (Nat.lcm i j) n ↔ Mem N i n ∧ Mem N j n := by
  constructor
  · rintro ⟨h, b, d⟩
    exact ⟨⟨h, b, Nat.dvd_trans (Nat.dvd_lcm_left i j) d⟩,
           ⟨h, b, Nat.dvd_trans (Nat.dvd_lcm_right i j) d⟩⟩
  · rintro ⟨⟨h, b, hi⟩, ⟨_, _, hj⟩⟩
    exact ⟨h, b, Nat.lcm_dvd hi hj⟩

/-- The two orientations of a strict multiple star give exactly the walk arcs. -/
theorem stars {i j : Nat} (hi : 0 < i) (hj : 0 < j) :
    ((i < j ∧ i ∣ j) ∨ (j < i ∧ j ∣ i)) ↔ i ≠ j ∧ (i ∣ j ∨ j ∣ i) := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨by omega, Or.inl b⟩
    · exact ⟨by omega, Or.inr b⟩
  · rintro ⟨a, b | b⟩
    · have h := Nat.le_of_dvd hj b
      exact Or.inl ⟨by omega, b⟩
    · have h := Nat.le_of_dvd hi b
      exact Or.inr ⟨by omega, b⟩

/-- Tensoring with one more outgoing arc multiplies the weight by the degree. -/
theorem tensor_step (degree k : Nat) : degree ^ (k+1) = degree ^ k * degree :=
  Nat.pow_succ _ _

/-- The degree-square expansion after clearing the denominator n squared. -/
theorem square_split (n N d tau r : Int)
    (degree : n*d = N + n*(tau-2) - r) :
    n^2*d^2 - N^2 - n^2*tau^2 =
    2*N*(n*(tau-2)-r) + (2*n+r)^2 - 2*n*tau*(2*n+r) := by
  have h := congrArg (fun t : Int => t*t) degree
  grind

/-- Covariance numerator for a mixture of two independent laws,
    with component masses u,v and common denominators absorbed into a,b,c,d. -/
theorem covariance (u v a b c d : Int) :
    (u+v)*(u*a*b+v*c*d) - (u*a+v*c)*(u*b+v*d) =
    u*v*(c-a)*(d-b) := by
  grind

/-- The unnormalised local excess for divisibility by a prime p.
    This is the difference of the two success probabilities times p^2*(p+1). -/
theorem local_excess (p : Int) (hp : 1 < p) :
    0 < p^2*(p+1) - (p-1)^3 - (p+1) := by
  have h := Int.mul_pos (show 0 < p by omega) (show 0 < p-1 by omega)
  have he : p^2*(p+1) - (p-1)^3 - (p+1) = 4*(p*(p-1)) := by grind
  omega

/-- Parity witness at vertex 2 for arbitrary numbers of walkers. -/
theorem even_gap (m k : Nat) : 2^k * ((2*m)/2)^k = (2*m)^k := by
  rw [← Nat.mul_pow]
  congr 1
  omega

theorem odd_gap (m k : Nat) : 2^k * ((2*m+1)/2)^k = (2*m+1-1)^k := by
  rw [← Nat.mul_pow]
  congr 1
  omega

/-- Exact degree comparison before taking powers. -/
theorem degree_contrast (n N d tau r : Int)
    (degree : n*d = N + n*(tau-2) - r) :
    n*d - (N-1) = n*(tau-2) - r + 1 := by
  omega

/-- In the centered profile, a common normalization term cancels.
    All values here are integer numerators after clearing denominators. -/
theorem profile_contrast (n tau k r z : Int) :
    (k * (n * (tau - 2) - r) - z) - (-k - z) =
    k * (n * (tau - 2) - r + 1) := by
  grind

/-- Equal comparisons force equal remainders even for different centers. -/
theorem remainder_injective {n tau k r s z w : Int} (hk : k ≠ 0)
    (eq : (k * (n * (tau - 2) - r) - z) - (-k - z) =
          (k * (n * (tau - 2) - s) - w) - (-k - w)) : r = s := by
  rw [profile_contrast, profile_contrast] at eq
  have h := Int.eq_of_mul_eq_mul_left hk eq
  omega

end DivisibilityWalk
