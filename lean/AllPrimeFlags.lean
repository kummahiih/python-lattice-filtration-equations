import SimultaneousFlags

/-! CLXVI. Global divisor test for the planar problem. A and D are the
fourth power of the length and squared covolume after common clearing.
The proof assumes the arithmetic consequences of lattice invariance. -/
namespace AllPrimeFlags

open SimultaneousFlags

def candidate (A D g m : Nat) : Prop :=
  0 < m ∧ A < m^2 * D ∧ m ∣ g

def necessary (A D g m k : Nat) : Prop :=
  0 < m ∧ 0 < k ∧ k ∣ m ∧ k^4 * A < m^2 * D ∧ m ∣ k^2 * g

theorem to_candidate {A D g m k : Nat} (h : necessary A D g m k) :
    candidate A D g (smaller m k) := by
  obtain ⟨hm, hk, _, metric, det⟩ := h
  have pos : 0 < smaller m k :=
    Nat.div_pos (Nat.gcd_le_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)
  exact ⟨pos, strict_slope hm hk metric, transverse hm det⟩

/-- A nonzero g below the threshold obstructs every multiplier, including
nonprimitive choices. For zero g the geometric minimum always works. -/
theorem exists_iff (A D g n : Nat) (hn : 0 < n)
    (floor : ∀ j, A < j^2 * D ↔ n ≤ j) :
    (∃ m k, necessary A D g m k) ↔ g = 0 ∨ n ≤ g := by
  constructor
  · rintro ⟨m, k, h⟩
    obtain ⟨_, metric, det⟩ := to_candidate h
    by_cases hz : g = 0
    · exact Or.inl hz
    · exact Or.inr (Nat.le_trans ((floor _).mp metric) (Nat.le_of_dvd (by omega) det))
  · rintro (hz | hg)
    · subst g
      exact ⟨n, 1, hn, by decide, Nat.one_dvd _, by simpa using (floor n).mpr (Nat.le_refl n),
             by simp⟩
    · exact ⟨g, 1, by omega, by decide, Nat.one_dvd _, by simpa using (floor g).mpr hg,
             by simp⟩

theorem minimum {A D g j m k : Nat}
    (least : ∀ s, candidate A D g s → j ≤ s)
    (h : necessary A D g m k) : j ≤ m ∧ (j = m → k = 1) := by
  have lower := least _ (to_candidate h)
  obtain ⟨hm, hk, hd, _, _⟩ := h
  have upper : smaller m k ≤ m := Nat.div_le_self _ _
  have gap : 1 < k → smaller m k < m := fun e => decrease hm e hd
  omega

end AllPrimeFlags
