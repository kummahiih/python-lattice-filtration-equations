import Std

/-! Arithmetic for the two shift ranges in chapter CXC. No analytic
assumptions on Hilbert spaces are built into these lemmas. -/
namespace SieveBands

/-- A nonzero periodic transform cannot vanish on 4B+1 consecutive
frequencies unless the period is at least twice the band width. -/
theorem first_bound {α : Type} (F : Int → α) (zero : α) (B L : Int)
    (period : ∀ k, F (k + L) = F k)
    (nonzero : ∃ k, 0 ≤ k ∧ k < L ∧ F k ≠ zero)
    (tested : ∀ d, -2*B ≤ d → d ≤ 2*B → F d = zero) :
    2*(2*B+1) ≤ L := by
  obtain ⟨k, hk, hL, hn⟩ := nonzero
  by_cases ht : 2*(2*B+1) ≤ L
  · exact ht
  exfalso
  apply hn
  by_cases h : k ≤ 2*B
  · exact tested k (by omega) h
  · rw [← show k - L + L = k by omega, period]
    exact tested (k-L) (by omega) (by omega)

/-- Three modulation bands starting at 0, w and 2w are disjoint.
The first two alone require only L ≥ 2w. -/
theorem band_slot (B L c c' b b' : Int) (hB : 0 ≤ B)
    (hb : -B ≤ b ∧ b ≤ B) (hb' : -B ≤ b' ∧ b' ≤ B)
    (hc : c = 0 ∨ c = 2*B+1 ∨ c = 4*B+2)
    (hc' : c' = 0 ∨ c' = 2*B+1 ∨ c' = 4*B+2)
    (hl : c+2*B < L) (hl' : c'+2*B < L)
    (eq : (c+b+B) % L = (c'+b'+B) % L) : c = c' ∧ b = b' := by
  rw [show (c+b+B) % L = c+b+B from Int.emod_eq_of_lt (by omega) (by omega),
      show (c'+b'+B) % L = c'+b'+B from Int.emod_eq_of_lt (by omega) (by omega)] at eq
  omega

/-- The only translation mapping the width-w Fourier interval into
itself is zero. Test the first and last frequencies. -/
theorem stabilizer (L w k : Int) (hw : 0 < w) (hl : 2*w ≤ L)
    (hk : 0 ≤ k ∧ k < L)
    (maps : ∀ j : Int, 0 ≤ j → j < w → (k+j) % L < w) : k = 0 := by
  have h := maps 0 (by omega) (by omega)
  rw [Int.add_zero, Int.emod_eq_of_lt hk.1 hk.2] at h
  have e := maps (w-1) (by omega) (by omega)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

/-- At lag 6k a length-five quadratic phase leaves a nontrivial
character on the five residues until the shift is a full period. -/
theorem chirp (k : Int) (lo : -4 ≤ k) (hi : k ≤ 4) (nz : k ≠ 0) :
    (2*k) % 5 ≠ 0 := by omega

def first (r : Int) : Prop := 0 ≤ r ∧ r < 30 ∧ r % 6 = 3
def second (s : Int) : Prop := s = 5 ∨ s = 25

/-- At a given displacement, among the first-to-second pairs at most
one pair of residues can contribute. Carries may be negative. -/
theorem unique_cross (r r' s s' h t t' : Int)
    (hr : first r) (hr' : first r') (hs : second s) (hs' : second s')
    (a : r+h = s+30*t) (a' : r'+h = s'+30*t') :
    r = r' ∧ s = s' ∧ t = t' := by
  unfold first at hr hr'
  unfold second at hs hs'
  omega

/-- Short shifts between sites in the second word necessarily change
residue. The two directions have different displacements modulo 30. -/
theorem second_shift (s u h t : Int) (hs : second s) (hu : second u)
    (a : s+h = u+30*t) (small : -29 ≤ h ∧ h ≤ 29) (nz : h ≠ 0) :
    (s = 5 ∧ u = 25 ∧ (h = -10 ∨ h = 20)) ∨
    (s = 25 ∧ u = 5 ∧ (h = 10 ∨ h = -20)) := by
  unfold second at hs hu
  omega

/-- These comparisons are present before the shift by one full period. -/
theorem saturation_lags (r s : Int) (hr : first r) (hs : second s) :
    (-28 ≤ s-r ∧ s-r ≤ 28) ∧ (-28 ≤ s-33 ∧ s-33 ≤ 28) := by
  unfold first at hr
  unfold second at hs
  omega

end SieveBands
