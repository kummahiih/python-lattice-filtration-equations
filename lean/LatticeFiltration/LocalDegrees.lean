import LatticeFiltration.GlueExtension
import LatticeFiltration.FullSections

/-! CCXVII: finite coordinate exponent ledgers. Integers record powers
of a chosen prime, with positive exponents denoting smaller lattices.
No logarithms, Euclidean metrics or valued-order-lattice structures are
assumed here. The determinant and glue bridges are in CCXV and CCXVI. -/
namespace LatticeFiltration.LocalDegrees

/-- Sum of the first n coordinates, starting with coordinate zero. -/
def prefixSum (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum a n + a n

/-- Degree gain from a to b, in units of log p. -/
def degreeChange (a b : Nat → Int) (n : Nat) : Int := prefixSum a n - prefixSum b n

def grade (a b : Nat → Int) (s t : Nat) : Int := degreeChange a b t - degreeChange a b s

theorem prefix_sub (a b : Nat → Int) (n : Nat) :
    prefixSum (fun i => a i - b i) n = degreeChange a b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum] at *; unfold degreeChange at *; simp only [prefixSum]; omega

theorem grade_step (a b : Nat → Int) (n : Nat) :
    grade a b n (n+1) = a n - b n := by
  simp only [grade, degreeChange, prefixSum]; omega

/-- The signed grade is the actual sum of the coordinate differences
in its interval, not an independently supplied list of grade lengths. -/
theorem grade_interval (a b : Nat → Int) (s k : Nat) :
    grade a b s (s+k) = prefixSum (fun i => a (s+i) - b (s+i)) k := by
  induction k with
  | zero => simp [grade, prefixSum]
  | succ k ih =>
    change grade a b s ((s+k)+1) = _
    unfold grade degreeChange at ih ⊢
    simp only [prefixSum]
    omega

theorem grade_telescope (a b : Nat → Int) (r s t : Nat) :
    grade a b r s + grade a b s t = grade a b r t := by
  unfold grade; omega

theorem change_compose (a b c : Nat → Int) (n : Nat) :
    degreeChange a b n + degreeChange b c n = degreeChange a c n := by
  unfold degreeChange; omega

theorem grade_compose (a b c : Nat → Int) (s t : Nat) :
    grade a b s t + grade b c s t = grade a c s t := by
  unfold grade degreeChange; omega

/-- Subtract lengths measured against any common reference exponent list.
For actual subgroup orders, the reference must dominate both lists. -/
theorem reference_independent (a b k : Nat → Int) (n : Nat) :
    degreeChange k b n - degreeChange k a n = degreeChange a b n := by
  unfold degreeChange; omega

theorem grade_reference_independent (a b k : Nat → Int) (s t : Nat) :
    grade k b s t - grade k a s t = grade a b s t := by
  unfold grade degreeChange; omega

/-- Joint coordinate intersection and sum account for all exponents. -/
theorem meet_join (a b : Nat → Int) (n : Nat) :
    prefixSum (fun i => max (a i) (b i)) n + prefixSum (fun i => min (a i) (b i)) n =
      prefixSum a n + prefixSum b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum]; by_cases h : a n ≤ b n
    · rw [Int.max_eq_right h, Int.min_eq_left h]; omega
    · rw [Int.max_eq_left (by omega), Int.min_eq_right (by omega)]; omega

/-- Product of finite coordinate residue counts, for nonnegative widths.
A coordinate interval of length p^w supplies that many representatives. -/
def width (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => width w n + w n

def indexProduct (p : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => indexProduct p w n * p ^ w n

theorem index_product (p : Nat) (w : Nat → Nat) (n : Nat) :
    indexProduct p w n = p ^ width w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [indexProduct, width, ih, Nat.pow_add]

theorem nested_width (a b : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → b i ≤ a i) :
    (width (fun i => (a i - b i).toNat) n : Int) = degreeChange a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have ht := h n (by omega)
    simp only [width, Int.natCast_add, degreeChange, prefixSum] at *
    omega

/-- Finite weighted pairing: shifting the target powers by -c changes
its degree by c times the total test weight, even for signed weights. -/
def weighted (w a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weighted w a b n + w n * (a n - b n)

theorem shift_right (w a b : Nat → Int) (c : Int) (n : Nat) :
    weighted w a (fun i => b i - c) n = weighted w a b n + c * prefixSum w n := by
  induction n with
  | zero => simp [weighted, prefixSum]
  | succ n ih =>
    simp only [weighted, prefixSum, ih]
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    grind

open GlueExtension

/-- In a common numerator chart both glue preimages must be tested.
The extra annihilator condition selects the primary part (for d a
multiple of the chosen prime power). No subgroup cardinality is assumed. -/
theorem primary_intersection (H K : Numerators n d) (x : Vec n) (q : Int) :
    (glue H (residue d x) ∧ glue K (residue d x) ∧
      residueScale d q (residue d x) = residue d (fun _ => 0)) ↔
    H.mem x ∧ K.mem x ∧ Congruent d (scale q x) (fun _ => 0) := by
  rw [glue_preimage, glue_preimage]
  change _ ∧ _ ∧ residue d (scale q x) = residue d (fun _ => 0) ↔ _
  exact ⟨fun ⟨h,k,e⟩ => ⟨h,k,Quotient.exact e⟩,
         fun ⟨h,k,e⟩ => ⟨h,k,Quotient.sound e⟩⟩

/-- Stage membership and primary annihilation descend together. The
stage predicate need not itself contain every denominator multiple. -/
theorem primary_stage (H : Numerators n d) (S : Vec n → Prop)
    (r : Residue n d) (q : Int) :
    (glue H r ∧ (∃ x, S x ∧ residue d x = r) ∧
       residueScale d q r = residue d (fun _ => 0)) ↔
    ∃ x, H.mem x ∧ S x ∧ residue d x = r ∧
       Congruent d (scale q x) (fun _ => 0) := by
  constructor
  · rintro ⟨h, ⟨x, hs, rfl⟩, e⟩
    exact ⟨x, (glue_preimage H x).mp h, hs, rfl, Quotient.exact e⟩
  · rintro ⟨x, h, hs, rfl, e⟩
    exact ⟨(glue_preimage H x).mpr h, ⟨x, hs, rfl⟩, Quotient.sound e⟩

end LatticeFiltration.LocalDegrees
