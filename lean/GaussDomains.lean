import Std

/-! CLX. Local divisibility constraints. A positive debt consumes valuation,
a negative debt supplies it. Inputs and every intermediate output are integral
precisely when their valuations are nonnegative. -/
namespace GaussDomains

def admissible (v : Int) : List Int → Prop
  | [] => 0 ≤ v
  | d :: ds => 0 ≤ v ∧ admissible (v - d) ds

def demand : List Int → Int
  | [] => 0
  | d :: ds => max 0 (d + demand ds)

/-- Both directions are essential. This threshold gives the largest domain. -/
theorem admissible_iff (v : Int) (ds : List Int) :
    admissible v ds ↔ demand ds ≤ v := by
  induction ds generalizing v with
  | nil => simp [admissible, demand]
  | cons d ds ih =>
    rw [admissible, demand, ih]
    omega

theorem demand_nonneg (ds : List Int) : 0 ≤ demand ds := by
  cases ds <;> simp [demand] <;> omega

/-- Concatenation is computed from the first guard and the translated second guard. -/
theorem demand_append (ds es : List Int) :
    demand (ds ++ es) = max (demand ds) (ds.sum + demand es) := by
  induction ds with
  | nil =>
    have := demand_nonneg es
    simp [demand]
    omega
  | cons d ds ih =>
    simp only [List.cons_append, List.sum_cons, demand, ih]
    omega

theorem endpoint_bound (ds : List Int) : max 0 ds.sum ≤ demand ds := by
  have h := demand_append ds []
  simp only [List.append_nil, demand, Int.add_zero] at h
  have := demand_nonneg ds
  omega

def joint : List (List Int) → Int
  | [] => 0
  | ds :: rest => max (demand ds) (joint rest)

/-- Simultaneous integrality in one valuation component. -/
theorem joint_iff (v : Int) (paths : List (List Int)) :
    joint paths ≤ v ↔ 0 ≤ v ∧ ∀ ds ∈ paths, admissible v ds := by
  induction paths with
  | nil => simp [joint]
  | cons ds paths ih =>
    have bound : ∀ a b : Int, max a b ≤ v ↔ a ≤ v ∧ b ≤ v := by
      intro a b
      omega
    rw [joint, bound, ih, List.forall_mem_cons, admissible_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

/-- An exponent b*e+r gives e-r elementary exponents b and r exponents b+1. -/
theorem block_sum (e b r : Nat) (hr : r ≤ e) :
    (e-r)*b + r*(b+1) = b*e + r := by
  have h : (e-r)+r = e := by omega
  calc
    _ = ((e-r)+r)*b + r := by grind
    _ = _ := by rw [h, Nat.mul_comm e b]

/-- In a conjugate pair, residues either both vanish or add to the ramification
index. This gives the reversed complement rule for the elementary exponents. -/
theorem complementary_blocks (e b c r s D : Nat) (hr : r < e) (hs : s < e)
    (h : b*e+r + (c*e+s) = D*e) :
    (r = 0 ∧ s = 0 ∧ b+c = D) ∨ (r+s = e ∧ b+c+1 = D) := by
  have h₁ : (b+c)*e + (r+s) = D*e := by grind
  have h₂ : (b+c)*e ≤ D*e := by omega
  have h₃ : D*e < (b+c+2)*e := by rw [Nat.add_mul (b+c) 2]; omega
  have h₄ := Nat.le_of_mul_le_mul_right h₂ (by omega : 0 < e)
  have h₅ := Nat.lt_of_mul_lt_mul_right h₃
  by_cases he : b+c = D
  · rw [he] at h₁
    omega
  · have he' : b+c+1 = D := by omega
    rw [← he', Nat.add_mul (b+c) 1, Nat.one_mul] at h₁
    omega

/-- Multiplication by 1+2ω scales the trace metric by three. -/
theorem trace_three (a b : Int) :
    (a-2*b)^2 - (a-2*b)*(2*a-b) + (2*a-b)^2 = 3*(a^2-a*b+b^2) := by
  grind

/-- A common denominator d gives a congruence modulo d*m, even when
the two outputs can both be nonintegral. -/
theorem clear_difference (x y d m : Int) :
    (∃ z : Int, x-y = d*(m*z)) ↔ d*m ∣ x-y := by
  simp only [Int.dvd_def, Int.mul_assoc]

/-- At equal pole depth a, cancellation of depth c drops exactly min a c
units from the threshold. No arithmetic of local fields is assumed here. -/
theorem cancellation (a c : Int) :
    max 0 (a-c) + min a c = a := by omega

/-- Agreement modulo the lattice plus integrality of one output forces
integrality of the other, stated in each cleared coefficient. -/
theorem joint_iff_difference (d x y : Int) :
    (d ∣ x ∧ d ∣ y) ↔ (d ∣ x ∧ d ∣ x-y) := by
  constructor
  · exact fun ⟨hx, hy⟩ => ⟨hx, Int.dvd_sub hx hy⟩
  · rintro ⟨hx, hd⟩
    have h := Int.dvd_sub hx hd
    rw [show x-(x-y) = y by omega] at h
    exact ⟨hx, h⟩

end GaussDomains
