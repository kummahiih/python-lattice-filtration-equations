import Std

/-! CLXXI. Evaluate separating polynomials on a joint label. -/
namespace JointProjectors

variable {ι : Type}

/-- Each entry is one coordinate and the rival's value there. -/
def selector (q d : ι → Rat) : List (ι × Rat) → Rat
  | [] => 1
  | (i,b) :: xs => (d i - b) / (q i - b) * selector q d xs

theorem keeps (q : ι → Rat) (xs : List (ι × Rat))
    (sep : ∀ p ∈ xs, q p.1 ≠ p.2) : selector q q xs = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    simp only [List.forall_mem_cons] at sep
    have h : q i - b ≠ 0 := by grind
    rw [selector, ih sep.2, Rat.mul_one, Rat.div_def, Rat.mul_inv_cancel _ h]

theorem kills (q d : ι → Rat) (i : ι) (xs : List (ι × Rat))
    (hit : (i,d i) ∈ xs) : selector q d xs = 0 := by
  induction xs with
  | nil => simp at hit
  | cons p xs ih =>
    rcases List.mem_cons.mp hit with he | h
    · subst p
      rw [selector, Rat.div_def, Rat.sub_self, Rat.zero_mul, Rat.zero_mul]
    · cases p
      rw [selector, ih h, Rat.mul_zero]

/-- The two columns of the two-point Walsh matrix. -/
theorem parity (x y : Int) :
    (∃ a b : Int, x = a+b ∧ y = a-b) ↔ x % 2 = y % 2 := by
  constructor
  · rintro ⟨a,b,hx,hy⟩
    omega
  · intro h
    exact ⟨(x+y)/2, (x-y)/2, by omega, by omega⟩

/-- Intersecting the divisibility tests on one common coordinate.
The combinatorial part of the proof supplies an attained maximum m. -/
theorem coordinate {α : Type} (power : α → Nat) (m : Nat) (z : Int)
    (bound : ∀ i, power i ≤ m) (attained : ∃ i, power i = m) :
    (∀ i, (2:Int) ^ power i ∣ z) ↔ (2:Int) ^ m ∣ z := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := attained
    rw [← hi]
    exact h i
  · intro hz i
    apply Int.dvd_trans _ hz
    have he : m = power i + (m - power i) := by have := bound i; omega
    conv => rhs; rw [he, Int.pow_add]
    exact Int.dvd_mul_right _ _

/-- At each step a width-j coordinate picks up exactly one extra
factor of two if and only if j exceeds the old depth. -/
theorem step (j k : Nat) :
    min (k+1) j = min k j + (if k < j then 1 else 0) := by
  split <;> omega

theorem index_step (widths : List Nat) (k : Nat) :
    (widths.map (min (k+1))).sum =
      (widths.map (min k)).sum + (widths.filter (fun j => k < j)).length := by
  induction widths with
  | nil => simp
  | cons j js ih =>
    by_cases h : k < j <;> simp [h, ih, step j k] <;> omega

end JointProjectors
