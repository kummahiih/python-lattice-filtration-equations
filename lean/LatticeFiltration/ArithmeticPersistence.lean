import LatticeFiltration.NeuralCalibration

/-!
Chapter CCXXIX. On a domain of sections, the two extremal increments
may be realized by different costs. This suffices to compute both common
price intervals. A single cost realizing both lets one test persistence
against that cost alone. The integer calculation at the end is independent
of the ordered-field model.
-/
namespace LatticeFiltration.ArithmeticPersistence

section Prices
open Lean.Grind Std
open LatticeFiltration.NeuralCalibration

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L : Type} [LE L] {D : Domains L R}
variable {C F G : L → R} {X : L} {s t l u p : R}

/-- The two bounds on nested increments add along a chain.
No extremizer or canonicality of the intermediate sections is needed. -/
theorem compose {l' u' : R} (a : Within D C F l u) (b : Within D F G l' u') :
    Within D C G (l+l') (u+u') := by
  intro X Y h
  obtain ⟨hl,hu⟩ := a X Y h
  obtain ⟨hl',hu'⟩ := b X Y h
  constructor <;> grind

/-- At the endpoints one can still guarantee weak support. -/
theorem support (left : Wins D C s X) (right : Wins D C t X)
    (f : Submod D F) (err : Within D C F l u)
    (low : s+u ≤ p) (high : p ≤ t+l) : Wins D F p X := by
  intro Y
  have dec := left (D.meet X Y)
  have inc := right (D.join X Y)
  have lo := (err (D.meet X Y) X (D.left X Y)).2
  have hi := (err X (D.join X Y) (D.lift X Y)).1
  have sub := f X Y
  have eq : p*(D.rank (D.join X Y)-D.rank Y) =
      p*(D.rank X-D.rank (D.meet X Y)) := by rw [D.modular]
  have dn := OrderedRing.mul_nonneg (show 0 ≤ p-s-u by grind) (D.lowerRank X Y)
  have en := OrderedRing.mul_nonneg (show 0 ≤ t+l-p by grind) (D.upperRank X Y)
  grind

/-- The two tight increments need only be attained separately. -/
theorem common_prices {allowed : (L → R) → Prop}
    (left : Wins D C s X) (right : Wins D C t X)
    (control : ∀ H, allowed H → Submod D H ∧ Within D C H l u)
    (lower : ∃ H A, allowed H ∧ 0 < D.rank X-D.rank A ∧
      H X-H A = (s+u)*(D.rank X-D.rank A))
    (upper : ∃ H B, allowed H ∧ 0 < D.rank B-D.rank X ∧
      H B-H X = (t+l)*(D.rank B-D.rank X)) (q : R) :
    ((∀ H, allowed H → Exposes D H q X) ↔ s+u < q ∧ q < t+l) ∧
    ((∀ H, allowed H → Wins D H q X) ↔ s+u ≤ q ∧ q ≤ t+l) := by
  obtain ⟨J,A,j,pa,ea⟩ := lower
  obtain ⟨K,B,k,pb,eb⟩ := upper
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro all
    have za := all J j A (by intro h; rw [h] at pa; grind)
    have zb := all K k B (by intro h; rw [h] at pb; grind)
    constructor
    · by_cases h : q ≤ s+u
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt pa)
        grind
      grind
    · by_cases h : t+l ≤ q
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt pb)
        grind
      grind
  · intro gap H h
    exact stable left right (control H h).1 (control H h).2 gap.1 gap.2
  · intro all
    have za := all J j A
    have zb := all K k B
    constructor
    · by_cases h : q < s+u
      · have := OrderedRing.mul_pos (show 0 < s+u-q by grind) pa
        grind
      grind
    · by_cases h : t+l < q
      · have := OrderedRing.mul_pos (show 0 < q-t-l by grind) pb
        grind
      grind
  · intro gap H h
    exact support left right (control H h).1 (control H h).2 gap.1 gap.2

/-- A simultaneous extremizer permits the quantifier exchange even
when no information is available on other pairs of adjacent stages. -/
theorem one_price {allowed : (L → R) → Prop}
    (left : Wins D C s X) (right : Wins D C t X)
    (control : ∀ H, allowed H → Submod D H ∧ Within D C H l u)
    (attain : ∃ H A B, allowed H ∧
      0 < D.rank X-D.rank A ∧ 0 < D.rank B-D.rank X ∧
      H X-H A = (s+u)*(D.rank X-D.rank A) ∧
      H B-H X = (t+l)*(D.rank B-D.rank X)) :
    (∀ H, allowed H → ∃ q, Exposes D H q X) ↔
      ∃ q, ∀ H, allowed H → Exposes D H q X := by
  constructor
  · intro survive
    have gap := (persistence_iff left right control attain).mp survive
    let q := (s+u+t+l)/2
    have mid : q*2 = s+u+t+l := Field.div_mul_cancel (by grind)
    exact ⟨q, fun H h =>
      stable left right (control H h).1 (control H h).2 (by grind) (by grind)⟩
  · rintro ⟨q,h⟩ H ok
    exact ⟨q,h H ok⟩

end Prices

section Integers

/-- Exclude a tie before taking the integer root. -/
theorem strict_floor {n d : Nat} (hn : 0 < n) (hd : 0 < d) (x : Nat) :
    x*d < n ↔ x ≤ (n-1)/d := by
  rw [Nat.le_div_iff_mul_le hd]
  omega

/-- Two consecutive powers suffice to verify the reported cutoff. -/
theorem maximum_modulus {n d e k : Nat} (hn : 0 < n) (hd : 0 < d)
    (lo : k^e ≤ (n-1)/d) (hi : (n-1)/d < (k+1)^e) (m : Nat) :
    m^e*d < n ↔ m ≤ k := by
  rw [strict_floor hn hd]
  constructor
  · intro h
    by_cases small : m ≤ k
    · exact small
    have := Nat.pow_le_pow_left (show k+1 ≤ m by omega) e
    omega
  · intro h
    exact Nat.le_trans (Nat.pow_le_pow_left h e) lo

/-- If the squared covolumes are a/b and c/d, multiplying the first
block by m contributes the square of its index m^r. Allow any exact
representation n/f of the powered ratio, including reduced fractions. -/
theorem determinant_test {a b c d r s n f : Nat}
    (den : 0 < a^s*d^r) (hf : 0 < f) (ratio : c^r*b^s*f = n*(a^s*d^r))
    (m : Nat) :
    ((m^r)^2*a)^s*d^r < c^r*b^s ↔ m^(2*r*s)*f < n := by
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.mul_assoc r 2 s, Nat.mul_comm r 2, Nat.mul_assoc _ (a^s) (d^r)]
  rw [← Nat.mul_lt_mul_right hf, ratio, Nat.mul_right_comm _ _ f,
    Nat.mul_lt_mul_right den]

/-- The two inequalities in the original determinant data verify the
entire cutoff, regardless of how the proposed integer root was found. -/
theorem verify_cutoff {a b c d r s n f k : Nat}
    (den : 0 < a^s*d^r) (hn : 0 < n) (hf : 0 < f)
    (ratio : c^r*b^s*f = n*(a^s*d^r)) :
    (((k^r)^2*a)^s*d^r < c^r*b^s ∧ c^r*b^s ≤ (((k+1)^r)^2*a)^s*d^r) ↔
      ∀ m : Nat, m^(2*r*s)*f < n ↔ m ≤ k := by
  rw [← Nat.not_lt, determinant_test den hf ratio, determinant_test den hf ratio]
  constructor
  · rintro ⟨lo,hi⟩
    rw [strict_floor hn hf] at lo hi
    exact maximum_modulus hn hf lo (Nat.lt_of_not_ge hi)
  · intro test
    exact ⟨(test k).mpr (Nat.le_refl k), fun h => Nat.not_succ_le_self k ((test (k+1)).mp h)⟩

end Integers
end LatticeFiltration.ArithmeticPersistence
