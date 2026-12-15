import Std

/-! Arithmetic and matching steps for CLIX. No model of finite rings,
complex characters or automorphic data is assumed to be installed. -/
namespace MatrixGauss

/-- The two relations use the same factor. Commutative products suffice,
including for characters of order greater than two. -/
theorem match_product {A : Type} [Mul A]
    (assoc : ∀ a b c : A, a * b * c = a * (b * c))
    (comm : ∀ a b : A, a * b = b * a)
    (phi psi left right factor : A)
    (h : phi = factor * psi) (k : right = factor * left) :
    psi * right = phi * left := by
  rw [h, k, ← assoc, comm psi factor]

/-- Linear characters in the upper unipotent average pair each free
entry with the opposite lower entry, here in the rank-three chart. -/
theorem trace_shear (a b c d e f x y z : Int) :
    (a + x*d + y*e) + (b + z*f) + c =
      (a + b + c) + (x*d + y*e + z*f) := by omega

/-- Counts of strictly upper triangular entries via successive columns. -/
def upper : Nat → Nat
  | 0 => 0
  | t+1 => upper t + t

theorem upper_twice (t : Nat) : 2 * upper t + t = t^2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [upper]
    grind

theorem norm_exponent (n t : Nat) :
    2 * (n*t + upper t) + t = t*(t + 2*n) := by
  have := upper_twice t
  grind

/-- If the rank-one Gauss norm squared is q, the free block and the
triangular factor give the exponent of the raw square multiplier. -/
theorem raw_norm (q n t : Nat) :
    (q^(n*t + upper t))^2 * q^t = q^(t*(t + 2*n)) := by
  rw [← Nat.pow_mul, Nat.mul_comm (n*t + upper t), ← Nat.pow_add, norm_exponent]

/-- A two-sided integral inverse up to an injective scale identifies
the entire normalization domain. Apply with scale equal to q^D. -/
theorem inverse_image {A : Type} (encode decode scale : A → A)
    (inj : ∀ x y, scale x = scale y → x = y)
    (left : ∀ x, decode (encode x) = scale x)
    (right : ∀ x, encode (decode x) = scale x)
    (comm : ∀ x, encode (scale x) = scale (encode x)) (z : A) :
    (∃ x, decode z = scale x) ↔ ∃ x, encode x = z := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, inj _ _ ?_⟩
    rw [← comm, ← hx, right]
  · rintro ⟨x, rfl⟩
    exact ⟨x, left x⟩

end MatrixGauss
