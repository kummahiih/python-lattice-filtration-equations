import Std

/-! Integral coordinates for the ternary Fourier square, with ω² = -1 - ω.
The trace calculation and the identification of matched planes are in CLVII. -/
namespace TernaryFourier

abbrev E := Int × Int

/-- Multiply by the positive primitive cube root. -/
def rot (z : E) : E := (-z.2, z.1 - z.2)

def add (z w : E) : E := (z.1 + w.1, z.2 + w.2)

def norm (z : E) : Int := z.1*z.1 - z.1*z.2 + z.2*z.2

/-- The nonconstant cyclic character sum vanishes coefficient by coefficient. -/
theorem orthogonality (z : E) : add (add z (rot z)) (rot (rot z)) = (0, 0) := by
  apply Prod.ext <;> simp [add, rot] <;> omega

/-- The signed corner sum, repeated for each of the three free entries. -/
def expand (z : E) : E :=
  let u := rot z
  let v := rot u
  (3*(u.1 - v.1), 3*(u.2 - v.2))

/-- Numerator of the normalization with denominator nine. -/
def numerator (z : E) : E := (2*z.2 - z.1, z.2 - 2*z.1)

theorem norm_expand (z : E) : norm (expand z) = 27 * norm z := by
  simp [norm, expand, rot]
  grind

theorem recover (z : E) : numerator (expand z) = (9*z.1, 9*z.2) := by
  apply Prod.ext <;> simp [numerator, expand, rot] <;> omega

/-- Both divisibility conditions together cut out exactly the expanded lattice. -/
theorem integral_iff_image (z : E) :
    (9 ∣ (numerator z).1 ∧ 9 ∣ (numerator z).2) ↔ ∃ w, expand w = z := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), ?_⟩
    simp [numerator] at ha hb
    apply Prod.ext <;> simp [expand, rot] <;> omega
  · rintro ⟨w, rfl⟩
    rw [recover]
    exact ⟨⟨w.1, rfl⟩, ⟨w.2, rfl⟩⟩

/-- At the opposite phase the normalized paths agree exactly at zero. -/
theorem opposite_phase (z : E) :
    numerator (expand z) = (-9*z.1, -9*z.2) ↔ z = (0, 0) := by
  rw [recover]
  cases z
  simp
  omega

/-- Pair the opposite nonzero frequencies in the inverse transform.
For w = a+bω one has w - conjugate(w) = b G, with G = 1+2ω. -/
theorem paired_difference (w : E) :
    (w.1 - (w.1-w.2), w.2 - (-w.2)) = (w.2, 2*w.2) := by
  apply Prod.ext <;> simp <;> omega

end TernaryFourier
