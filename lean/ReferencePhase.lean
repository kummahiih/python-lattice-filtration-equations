import Std

/-! CLXXIII. Two signed coefficients on a lattice shell.
These are ideal pointwise integer measurements, with no wave dynamics. -/
namespace ReferencePhase

/-- At the quarter turn the shell signal is imaginary. The reference
has real part u and imaginary part v. -/
def reading (a b u v : Int) := u^2 + (a-b+v)^2

theorem swap_gap (a b u v : Int) :
    reading a b u v - reading b a u v = 4*v*(a-b) := by
  unfold reading
  grind

theorem indistinguishable (a b u v : Int) :
    reading a b u v = reading b a u v ↔ v = 0 ∨ a = b := by
  have h := swap_gap a b u v
  constructor
  · intro he
    rw [he, Int.sub_self] at h
    have hz := Int.mul_eq_zero.mp h.symm
    rcases hz with hp | hp
    · left
      omega
    · right
      omega
  · rintro (rfl | rfl) <;> omega

/-- Recover signed weights using a total, a dark-reference reading
and one aligned unit-reference reading. -/
theorem reconstruct (a b : Int) :
    let d := reading a b 0 1 - reading a b 0 0 - 1
    2*(a+b)+d = 4*a ∧ 2*(a+b)-d = 4*b := by
  simp only [reading]
  grind

/-- Boundary extension recovers precisely the harmonic triples. -/
theorem recovers (a m b : Int) :
    (∃ h : Int, 2*h = a+b ∧ h = m) ↔ 2*m = a+b := by
  simp

/-- The four edge neighbours in a three-by-three square. -/
theorem square_extension (a b c d : Int) :
    (∃ h : Int, 4*h = a+b+c+d) ↔ (a+b+c+d) % 4 = 0 := by
  constructor
  · rintro ⟨h, he⟩
    omega
  · intro hm
    exact ⟨(a+b+c+d)/4, by omega⟩

end ReferencePhase
