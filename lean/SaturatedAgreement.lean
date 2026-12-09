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

end SaturatedAgreement
