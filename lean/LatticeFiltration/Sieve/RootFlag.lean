import Std.Tactic

/-! A diagonal flag enters the axes of each distinct squared length together.
The list of positive lengths may contain repetitions from any number of rows.
Constructing this diagonal metric from the marked graph is external. -/
namespace Sieve.RootFlag

/-- Count the distinct positive lengths at or below a threshold.
At a present positive length this is its one-based stage of entry. -/
def entry (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => entry lengths k + if k + 1 ∈ lengths then 1 else 0

/-- Other axes cannot insert a stage between consecutive integer lengths. -/
theorem entry_gap (lengths : List Nat) (a b : Nat)
    (ha : a ∈ lengths) (hb : b ≤ a) (hc : a ≤ b + 1) :
    entry lengths a - entry lengths b = a - b := by
  by_cases e : a = b
  · simp [e]
  have e' : a = b + 1 := by omega
  subst a
  rw [entry, ite_eq_left ha]
  omega

/-- For the retained and deleted origins, the common offset can be arbitrary.
Only the upper length must be present for the threshold identity. -/
theorem origin_bit (lengths : List Nat) (m c : Nat)
    (ha : c + (m+1)/2 ∈ lengths) :
    entry lengths (c + (m+1)/2) - entry lengths (c + m/2) = m % 2 := by
  rw [entry_gap lengths _ _ ha (by omega) (by omega)]
  omega

/-- For a balanced or one-extra row, ordered pairs have the same excess. -/
theorem pair_count (r d : Nat) (lo : d ≤ r) (hi : r ≤ d + 1) :
    r*r + d*d = 2*r*d + (r-d) := by
  rw [Nat.mul_assoc]
  rcases (show r = d ∨ r = d + 1 by omega) with h | h <;> subst r
  · omega
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- The same stage readout works on the same-status and different-status
ordered histories, counting repeated origins. -/
theorem history_bit (lengths : List Nat) (m c r d : Nat)
    (hr : r = (m+1)/2) (hd : d = m/2)
    (ha : c + (r*r + d*d) ∈ lengths) :
    entry lengths (c + (r*r + d*d)) - entry lengths (c + 2*r*d) = m % 2 := by
  have count := pair_count r d (by omega) (by omega)
  rw [entry_gap lengths _ _ ha (by omega) (by omega)]
  omega

end Sieve.RootFlag
