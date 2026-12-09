import Std
import GuardedTransformation

namespace SaturatedAgreement

/-! CXLII. The integer coordinate chart and its inverse are supplied.
The detector acts only on the complementary coordinates in this chart.
The proof does not compute a matrix normal form or establish the
rank-to-injectivity bridge for Python matrices. -/

theorem kernel_chart_iff {K Q A B : Type} (chart : K × Q → A)
    (coords : A → K × Q) (zero : Q) (outZero : B)
    (detector : A → B) (tail : Q → B)
    (rightInv : ∀ x, chart (coords x) = x)
    (_leftInv : ∀ z, coords (chart z) = z)
    (factor : ∀ z, detector (chart z) = tail z.2)
    (tailKernel : ∀ q, tail q = outZero ↔ q = zero)
    (x : A) :
    detector x = outZero ↔ ∃ k, chart (k, zero) = x := by
  constructor
  · intro hx
    have h : tail (coords x).2 = outZero := by
      rw [← factor (coords x), rightInv x]
      exact hx
    have hz := (tailKernel (coords x).2).mp h
    refine ⟨(coords x).1, ?_⟩
    rw [← hz]
    exact rightInv x
  · rintro ⟨k, hk⟩
    rw [← hk, factor]
    exact (tailKernel zero).mpr rfl

theorem unique_kernel_coordinates {K Q A : Type}
    (chart : K × Q → A) (coords : A → K × Q) (zero : Q)
    (leftInv : ∀ z, coords (chart z) = z)
    (k l : K) (h : chart (k, zero) = chart (l, zero)) : k = l := by
  have hh := congrArg coords h
  rw [leftInv, leftInv] at hh
  exact congrArg Prod.fst hh

/-- Exact integer detector values are torsion-free: a nonzero multiple
cannot conceal a failed guard. This is the saturation implication. -/
theorem integer_kernel_saturated {D : Type} (a : Int) (ha : a ≠ 0)
    (values : D → Int) (h : ∀ d, a * values d = 0) :
    ∀ d, values d = 0 := by
  intro d
  exact (Int.mul_eq_zero.mp (h d)).resolve_left ha

/-- A concrete mixed-vector kernel, rather than a whole-coordinate block. -/
def mixedChart (z : (Int × Int) × (Int × Int)) :
    (Int × Int) × (Int × Int) :=
  ((z.1.1 + z.2.1, -z.1.1), (z.1.2, z.2.2))

def mixedCoords (x : (Int × Int) × (Int × Int)) :
    (Int × Int) × (Int × Int) :=
  ((-x.1.2, x.2.1), (x.1.1 + x.1.2, x.2.2))

def mixedDetector (x : (Int × Int) × (Int × Int)) : Int × Int :=
  (x.1.1 + x.1.2, x.2.2)

theorem mixed_kernel (x : (Int × Int) × (Int × Int)) :
    mixedDetector x = (0, 0) ↔
      ∃ k : Int × Int, mixedChart (k, (0, 0)) = x := by
  apply kernel_chart_iff mixedChart mixedCoords (0, 0) (0, 0)
    mixedDetector id
  · intro y
    apply Prod.ext
    · apply Prod.ext <;> simp [mixedChart, mixedCoords] <;> omega
    · rfl
  · intro z
    apply Prod.ext
    · apply Prod.ext <;> simp [mixedChart, mixedCoords]
    · apply Prod.ext <;> simp [mixedChart, mixedCoords] <;> omega
  · intro z
    apply Prod.ext
    · simp [mixedChart, mixedDetector] <;> omega
    · rfl
  · intro q
    rfl

/-! CXLIII: nested domains. An inherited ambient stage is pulled back
to the kernel chart. Its image is the intersection, not an assertion
of intrinsic slope canonicality. -/

theorem intersection_chart {K A D : Type} (entry : K → A)
    (outer : A → Prop) (detector : A → D) (zero : D)
    (lands : ∀ k, outer (entry k))
    (covers : ∀ x, outer x → ∃ k, entry k = x) (x : A) :
    (outer x ∧ detector x = zero) ↔
      ∃ k, entry k = x ∧ detector (entry k) = zero := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := covers x h.1
    refine ⟨k, hk, ?_⟩
    rw [hk]
    exact h.2
  · rintro ⟨k, hk, h⟩
    rw [← hk]
    exact ⟨lands k, h⟩

/-- Saturation is transitive, with integer scaling supplied. -/
theorem nested_saturation {A : Type} (scale : Int → A → A)
    (inner outer : A → Prop) (subset : ∀ x, inner x → outer x)
    (outerSat : ∀ a x, a ≠ 0 → outer (scale a x) → outer x)
    (innerSat : ∀ a x, a ≠ 0 → outer x → inner (scale a x) → inner x)
    (a : Int) (x : A) (ha : a ≠ 0) (h : inner (scale a x)) :
    inner x :=
  innerSat a x ha (outerSat a x ha (subset (scale a x) h)) h

/-- The order reversal example: the inherited mixed direction has
squared length 13, while the other kernel direction has length 9. -/
theorem inherited_length_reversal : (9 : Int) < 3*3 + 4 := by decide

/-! CXLIV: exact short-vector span stages. The finite prefix spanning
property is supplied, rather than a formal proof of enumeration. -/

/-- Two supplied equal spans have identical annihilators.
The greedy span-coverage premise is external. -/
theorem annihilator_stage_agreement {X D : Type}
    (shortSpan selectedSpan : X → Prop) (evaluate : D → X → Int)
    (covers : ∀ x, shortSpan x → selectedSpan x)
    (lands : ∀ x, selectedSpan x → shortSpan x) (d : D) :
    (∀ x, shortSpan x → evaluate d x = 0) ↔
      (∀ x, selectedSpan x → evaluate d x = 0) := by
  constructor
  · intro h x hx
    exact h x (lands x hx)
  · intro h x hx
    exact h x (covers x hx)

/-- Under the rank-two determinant bound for two independent shortest
vectors, a strictly destabilizing shortest line precludes a tied
second minimum. The Gram-area inequality is an external premise. -/
theorem destabilizing_excludes_tie (a D : Int)
    (destabilizing : a*a < D) (tieBound : D ≤ a*a) : False := by
  omega

theorem tilted_minima_not_degree_split :
    (6 : Int) < 7 ∧ 6*7-3*3 = 33 ∧ 33 ≤ 6*6 := by decide

end SaturatedAgreement
