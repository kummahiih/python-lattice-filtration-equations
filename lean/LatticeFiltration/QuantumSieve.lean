import Std

/-! Arithmetic certificates for chapter CLXXXVIII. The slots are the residue
within a 30-site cell and the Fourier index of the cell register. -/
namespace QuantumSieve

/-- Logical labels 0 and 1 designate the first-divisor classes 3 and 5. -/
def site (j r : Int) : Prop :=
  (j = 0 ∧ (r = 3 ∨ r = 9 ∨ r = 15 ∨ r = 21 ∨ r = 27)) ∨
  (j = 1 ∧ (r = 5 ∨ r = 25))

theorem sieve_sites (j r : Int) (lo : 0 ≤ r) (hi : r < 30) :
    site j r ↔ r % 2 ≠ 0 ∧
      ((j = 0 ∧ r % 3 = 0) ∨ (j = 1 ∧ r % 3 ≠ 0 ∧ r % 5 = 0)) := by
  unfold site
  omega

/-- A +2 comparison between the two supports has one source per cell. -/
theorem single_overlap (r : Int) :
    (site 0 r ∧ site 1 (r + 2)) ↔ r = 3 := by
  unfold site
  omega

def small (a : Int) : Prop := -1 ≤ a ∧ a ≤ 1

theorem stays_in_cell {j r a : Int} (hr : site j r) (ha : small a) :
    0 ≤ r + a ∧ r + a < 30 := by
  unfold site at hr
  unfold small at ha
  omega

/-- Every checked frequency occurs in the error comparison with shift +2. -/
theorem error_differences (d : Int) (h : -2 ≤ d ∧ d ≤ 2) :
    ∃ b b' : Int, small b ∧ small b' ∧ b' - b = d := by
  refine ⟨if d < 0 then 1 else -1, (if d < 0 then 1 else -1) + d, ?_⟩
  unfold small
  split <;> omega

/-- The nonzero coefficient premise is the Fourier inversion step in the text.
The zero premise is the off-diagonal error-correction condition. -/
theorem six_required {α : Type} (F : Int → α) (zero : α) (L : Int)
    (period : ∀ k, F (k + L) = F k)
    (nonzero : ∃ k, 0 ≤ k ∧ k < L ∧ F k ≠ zero)
    (tested : ∀ d, -2 ≤ d → d ≤ 2 → F d = zero) : 6 ≤ L := by
  obtain ⟨k, hk, hL, hn⟩ := nonzero
  by_cases h : 6 ≤ L
  · exact h
  exfalso
  apply hn
  by_cases hsmall : k ≤ 2
  · exact tested k (by omega) hsmall
  · rw [← show k - L + L = k by omega, period]
    exact tested (k - L) (by omega) (by omega)

/-- Add one to the Fourier bin before reducing, so the two bands are
0,1,2 and 3,4,5 even when L is greater than six. -/
def bin (L j b : Int) := (3*j + b + 1) % L

theorem band {L j r b : Int} (size : 6 ≤ L) (hr : site j r) (hb : small b) :
    bin L j b = 3*j + b + 1 := by
  unfold bin
  unfold site at hr
  unfold small at hb
  apply Int.emod_eq_of_lt <;> omega

/-- Every occupied pair of output coordinates identifies one input term
and one error. Only the two error indices may be read out. -/
theorem separated {L j j' r r' a a' b b' : Int} (size : 6 ≤ L)
    (hr : site j r) (hr' : site j' r')
    (ha : small a) (ha' : small a') (hb : small b) (hb' : small b')
    (freq : bin L j b = bin L j' b') (pos : r + a = r' + a') :
    j = j' ∧ r = r' ∧ a = a' ∧ b = b' := by
  rw [band size hr hb, band size hr' hb'] at freq
  unfold site at hr hr'
  unfold small at ha ha' hb hb'
  omega

/-- The five integer Fourier equations at length six. For real data the
negative frequencies are conjugates. Use 1 and exp(2πi/6) as coordinates. -/
def kernel6 (a b c d e f : Int) : Prop :=
  a + b + c + d + e + f = 0 ∧
  a - c - d + f = 0 ∧ b + c - e - f = 0 ∧
  a - b + d - e = 0 ∧ b - c + e - f = 0

theorem alternating_iff (a b c d e f : Int) :
    kernel6 a b c d e f ↔ b = -a ∧ c = a ∧ d = -a ∧ e = a ∧ f = -a := by
  unfold kernel6
  omega

theorem gram (a : Int) :
    a*a + (-a)*(-a) + a*a + (-a)*(-a) + a*a + (-a)*(-a) = 6*(a*a) := by
  simp only [Int.neg_mul_neg]
  omega

end QuantumSieve
