import LatticeFiltration.Sieve.RootTower

/-!
CCXIII. Independent pairs of dyadic jump classes.

An axis has earlier classes labelled by `some i`, in the order of the
given list, and a final reset labelled by `none`. For the lattice model
take each earlier class exactly once. The identities also hold for
arbitrary lists. Period multiplicities are distinct from the observed
event counts that define the metric.
-/
namespace Sieve.TensorMeans

variable {I J : Type}

def period (xs : List I) : Int := 2 ^ xs.length

/-- Sum over a complete period. The last class occurs exactly once. -/
def total : List I → (Option I → Int) → Int
  | [], x => x none
  | i :: xs, x => period xs * x (some i) + total xs x

private theorem fold_total (xs : List I) (x : Option I → Int) (s : Int) :
    (xs.map (fun i => x (some i))).foldl (fun u v => 2*u + v) s + x none =
      period xs * s + total xs x := by
  induction xs generalizing s with
  | nil => simp [period, total]
  | cons i xs ih =>
    rw [List.map_cons, List.foldl_cons, ih, total]
    simp only [period, List.length_cons, Int.pow_succ]
    grind

theorem total_eq (xs : List I) (x : Option I → Int) :
    total xs x = RootTower.weighted (xs.map (fun i => x (some i))) + x none := by
  simpa [RootTower.weighted] using (fold_total xs x 0).symm

/-- The one-axis test used in each row and column is the actual jump
span of CXCV, including its recursive integral lift. -/
theorem jump_iff (xs : List I) (x : Option I → Int) :
    RootTower.JumpSpan (xs.map (fun i => x (some i))) (x none) ↔
      period xs ∣ total xs x := by
  simp only [RootTower.jump_span_iff, List.length_map, total_eq, period]

def shear (xs : List I) (x : Option I → Int) : Option I → Int
  | some i => x (some i)
  | none => total xs x

def undo (xs : List I) (y : Option I → Int) : Option I → Int
  | some i => y (some i)
  | none => y none - RootTower.weighted (xs.map (fun i => y (some i)))

theorem undo_shear (xs : List I) (x : Option I → Int) : undo xs (shear xs x) = x := by
  funext i
  cases i with
  | some => rfl
  | none =>
    simp only [undo, shear, total_eq]
    omega

theorem shear_undo (xs : List I) (x : Option I → Int) : shear xs (undo xs x) = x := by
  funext i
  cases i with
  | some => rfl
  | none =>
    simp only [shear, total_eq, undo]
    omega

private theorem linear (xs : List I) (c : Int) (x y : Option I → Int) :
    total xs (fun i => c * x i + y i) = c * total xs x + total xs y := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [total, ih]
    grind

/-- The joint numerator does not depend on the order of summation. -/
theorem exchange (xs : List I) (ys : List J) (A : Option I → Option J → Int) :
    total xs (fun i => total ys (A i)) =
      total ys (fun j => total xs (fun i => A i j)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [total, ih]
    exact (linear ys (period xs) (A (some i))
      (fun j => total xs (fun k => A k j))).symm

private theorem recover_last (xs : List I) (x : Option I → Int) (m : Int)
    (h : ∀ i, m ∣ x (some i)) (all : m ∣ total xs x) : m ∣ x none := by
  induction xs with
  | nil => exact all
  | cons i xs ih =>
    apply ih
    obtain ⟨a, ha⟩ := h i
    obtain ⟨b, hb⟩ := all
    rw [total, ha] at hb
    exact ⟨b - period xs * a, by grind⟩

/-- In sheared coordinates only the last axis carries a modulus. -/
def scale (xs : List I) : Option I → Int
  | some _ => 1
  | none => period xs

def Slices (xs : List I) (ys : List J) (A : Option I → Option J → Int) : Prop :=
  (∀ i, period ys ∣ total ys (A i)) ∧
  (∀ j, period xs ∣ total xs (fun i => A i j))

/-- Product of the two diagonal moduli after applying both shears. -/
def ProductTest (xs : List I) (ys : List J) (A : Option I → Option J → Int) : Prop :=
  ∀ i j, scale xs i * scale ys j ∣ shear xs (fun t => shear ys (A t) j) i

/-- Row and column means need exactly one additional joint mean test. -/
theorem product_iff (xs : List I) (ys : List J) (A : Option I → Option J → Int) :
    ProductTest xs ys A ↔
      Slices xs ys A ∧ period xs * period ys ∣ total xs (fun i => total ys (A i)) := by
  constructor
  · intro test
    have joint : period xs * period ys ∣ total xs (fun i => total ys (A i)) :=
      test none none
    refine ⟨⟨?_, ?_⟩, joint⟩
    · have h : ∀ i, period ys ∣ total ys (A (some i)) :=
        fun i => by simpa [scale, shear] using test (some i) none
      intro i
      cases i with
      | some k => exact h k
      | none =>
        refine recover_last xs (fun k => total ys (A k)) _ h ?_
        obtain ⟨b, hb⟩ := joint
        exact ⟨period xs * b, by grind⟩
    · have h : ∀ j, period xs ∣ total xs (fun i => A i (some j)) :=
        fun j => by simpa [scale, shear] using test none (some j)
      intro j
      cases j with
      | some k => exact h k
      | none =>
        refine recover_last ys (fun k => total xs (fun i => A i k)) _ h ?_
        rw [← exchange xs ys A]
        obtain ⟨b, hb⟩ := joint
        exact ⟨period ys * b, by rw [hb, Int.mul_assoc]⟩
  · rintro ⟨⟨rows, cols⟩, joint⟩ i j
    cases i with
    | none =>
      cases j with
      | none => exact joint
      | some k => simpa [scale, shear] using cols (some k)
    | some k =>
      cases j with
      | none => simpa [scale, shear] using rows (some k)
      | some l => simp [scale]

def spike (t : Int) : Option I → Int
  | none => t
  | some _ => 0

def corner (t : Int) (i : Option I) (j : Option J) : Int := spike (spike t i) j

private theorem spike_total (xs : List I) (t : Int) : total xs (spike t) = t := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [total, spike, ih]

private theorem row_total (ys : List J) (t : Int) (i : Option I) :
    total ys (corner t i) = spike t i :=
  spike_total ys (spike t i)

private theorem col_total (xs : List I) (t : Int) (j : Option J) :
    total xs (fun i => corner t i j) = spike t j := by
  have swap : (fun i : Option I => corner t i j) = spike (spike t j) := by
    funext i
    cases i <;> cases j <;> rfl
  rw [swap, spike_total]

theorem corner_slices_iff (xs : List I) (ys : List J) (t : Int) :
    Slices xs ys (corner t) ↔ period xs ∣ t ∧ period ys ∣ t := by
  simp only [Slices, row_total, col_total]
  constructor
  · rintro ⟨rows, cols⟩
    exact ⟨cols none, rows none⟩
  · rintro ⟨hp, hq⟩
    constructor
    · intro i
      cases i <;> simp [spike, hq]
    · intro j
      cases j <;> simp [spike, hp]

/-- The double reset needs the product of the periods. -/
theorem corner_iff (xs : List I) (ys : List J) (t : Int) :
    ProductTest xs ys (corner t) ↔ period xs * period ys ∣ t := by
  simp only [product_iff, corner_slices_iff, row_total, spike_total]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨b, hb⟩ := h
  exact ⟨⟨period ys * b, by rw [hb, Int.mul_assoc]⟩, ⟨period xs * b, by grind⟩⟩

/-- Order the positive depths so that P divides Q. The value Q at the
sole double reset passes every slice and fails the product test. -/
theorem corner_failure (xs : List I) (ys : List J) (hp : 1 < period xs)
    (hdiv : period xs ∣ period ys) :
    Slices xs ys (corner (period ys)) ∧ ¬ ProductTest xs ys (corner (period ys)) := by
  rw [corner_slices_iff, corner_iff]
  refine ⟨⟨hdiv, ⟨1, by simp⟩⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hq : 0 < period ys := Int.pow_pos (by decide)
  have eq : period xs * b = 1 := by
    have h : period xs * b * period ys = 1 * period ys := by grind
    exact Int.le_antisymm (Int.le_of_mul_le_mul_right (Int.le_of_eq h) hq)
      (Int.le_of_mul_le_mul_right (Int.le_of_eq h.symm) hq)
  by_cases pos : 1 ≤ b
  · have := Int.mul_le_mul_of_nonneg_left pos (show 0 ≤ period xs by omega)
    rw [Int.mul_one] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show b ≤ 0 by omega)
      (show 0 ≤ period xs by omega)
    rw [Int.mul_zero] at this
    omega

end Sieve.TensorMeans
