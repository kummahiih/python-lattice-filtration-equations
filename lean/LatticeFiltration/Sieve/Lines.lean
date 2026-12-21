import LatticeFiltration.Sieve.Polynomial

/-!
The binary lattice supplies both a filter on coefficients and a test
on the final axis. We choose a sparse family of integer polynomials.
This choice is separate from the construction of the lattice itself.
-/
namespace Sieve.Lines
open Sieve RootTower

def sample (r a b c t : Nat) := a*t^r + b*t + c

private theorem powers_agree (r t : Nat) (hr : 0 < r) :
    t^r % 2 = t % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one t with h|h
  · rw [h, Nat.zero_pow hr]
  · rw [h, Nat.one_pow]

/-- At every exponent, the positive powers of t all have the same low bit. -/
theorem parity_lattice (r a b c : Nat) (hr : 0 < r) :
    (∀ t, sample r a b c t % 2 = 1) ↔
      c % 2 = 1 ∧ JumpSpan [(a : Int)] (b : Int) := by
  rw [jump_span_iff]
  simp [weighted]
  constructor
  · intro h
    have H := h 0
    have J := h 1
    simp [sample, Nat.zero_pow hr] at H J
    omega
  · rintro ⟨hc,hab⟩ t
    unfold sample
    rw [Nat.add_mod, Nat.add_mod (a*t^r) (b*t), Nat.mul_mod a, Nat.mul_mod b, powers_agree r t hr]
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;> rw [ht] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

/-- The positive axis coordinates in question lie in the jump lattice. -/
def axis (d y : Nat) := JumpSpan (List.replicate d 0) (y : Int)

theorem axis_iff (d y : Nat) : axis d y ↔ 2^d ∣ y := by
  rw [axis, final_indicator_iff, ← Int.natCast_dvd_natCast]
  simp

/-- The first positive point on the axis is the period. -/
def first (d y : Nat) : Prop :=
  0 < y ∧ axis d y ∧ ∀ z, 0 < z → axis d z → y ≤ z

theorem first_iff (d y : Nat) : first d y ↔ y = 2^d := by
  have hp := Nat.two_pow_pos d
  constructor
  · rintro ⟨hy,ha,hmin⟩
    exact Nat.le_antisymm (hmin _ hp ((axis_iff _ _).mpr (Nat.dvd_refl _)))
      (Nat.le_of_dvd hy ((axis_iff _ _).mp ha))
  · rintro rfl
    exact ⟨hp, (axis_iff _ _).mpr (Nat.dvd_refl _),
      fun z hz h => Nat.le_of_dvd hz ((axis_iff _ _).mp h)⟩

theorem prefix_axis (N n d : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    Walker.allOnes d N n ↔ axis d (N/n+1) := by
  rw [Walker.all_ones_iff _ _ _ hn ho, axis_iff]

/-- The complete probability run is equivalent to hitting that first point. -/
theorem complete_axis (L : Nat → Nat) (N n d : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    Walker.rootRun L d N n ↔ first d (N/n+1) := by
  rw [Walker.probability_run_iff _ _ _ _ hn ho hL, first_iff]
  have := Nat.two_pow_pos d
  omega

/-- Extending the whole three-term repunit gives a factored cubic. -/
theorem four_terms (t : Nat) :
    t^3+t^2+t+1 = (t+1)*(t^2+1) := by grind

/-- One residue for each input parity, with a unique representative. -/
theorem two_residues (c d p n : Nat) (hc : c % 2 = 1) (hd : 1 ≤ d)
    (hp : p < 2) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ t, t < 2^d ∧ t % 2 = p ∧ Walker.allOnes d (n * Polynomial.row c t) n ∧
      ∀ u, u < 2^d → u % 2 = p → Walker.allOnes d (n * Polynomial.row c u) n → u = t := by
  obtain ⟨t, ht, he, obs⟩ := Polynomial.prefix_exists c d p n hc hd hp hn ho
  exact ⟨t,ht,he,obs, fun u hu hpar hobs =>
    Polynomial.prefix_unique c u t d n hn ho hu ht (hpar.trans he.symm) hobs obs⟩

end Sieve.Lines
