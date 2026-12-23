import LatticeFiltration.Sieve.RootFlag

/-!
CCXIII. A marked row supplies its retained and deleted counts.
The offset is zero for histories and one for the regularized Gram.
The walk law and construction of the lattice from a graph are external.
-/
namespace Sieve.TensorReadout

abbrev Row := Nat × Nat

def Valid (xs : List Row) : Prop :=
  ∀ r ∈ xs, r.2 ≤ r.1 ∧ r.1 ≤ r.2 + 1

private theorem tail_valid {r : Row} {xs : List Row} (h : Valid (r :: xs)) : Valid xs :=
  fun s hs => h s (List.mem_cons.mpr (Or.inr hs))

/-- Sum of product weights on words with even and odd deletion counts.
Prepending a deleted origin exchanges the classes. -/
def totals (c : Nat) : List Row → Nat × Nat
  | [] => (1, 0)
  | r :: xs =>
    let t := totals c xs
    ((c + r.1) * t.1 + (c + r.2) * t.2,
     (c + r.1) * t.2 + (c + r.2) * t.1)

def bits : List Row → Nat
  | [] => 1
  | r :: xs => (r.1 - r.2) * bits xs

def volume (c : Nat) : List Row → Nat
  | [] => 1
  | r :: xs => ((c + r.1) + (c + r.2)) * volume c xs

theorem total_mass (c : Nat) (xs : List Row) :
    (totals c xs).1 + (totals c xs).2 = volume c xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [totals, volume, ← ih, Nat.add_mul, Nat.mul_add]
    omega

/-- Equal padding of both statuses leaves the parity excess unchanged. -/
theorem balance (c : Nat) (xs : List Row) (h : Valid xs) :
    (totals c xs).1 = (totals c xs).2 + bits xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    have tail := ih (tail_valid h)
    have hr := h r (by simp)
    simp only [totals, bits]
    rcases (show r.1 = r.2 ∨ r.1 = r.2 + 1 by omega) with eq | eq
    · rw [eq, Nat.sub_self, Nat.zero_mul]
      omega
    · rw [show r.1 - r.2 = 1 by omega, show c + r.1 = c + r.2 + 1 by omega]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

theorem bits_le_one (xs : List Row) (h : Valid xs) : bits xs ≤ 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    have hr := h r (by simp)
    have tail := ih (tail_valid h)
    rw [bits]
    exact Nat.le_trans (Nat.mul_le_mul (show r.1 - r.2 ≤ 1 by omega) tail) (Nat.le_refl 1)

theorem bits_one_iff (xs : List Row) (h : Valid xs) :
    bits xs = 1 ↔ ∀ r ∈ xs, r.1 = r.2 + 1 := by
  induction xs with
  | nil => simp [bits]
  | cons r xs ih =>
    have hr := h r (by simp)
    rw [bits, List.forall_mem_cons, ← ih (tail_valid h)]
    rcases (show r.1 = r.2 ∨ r.1 = r.2 + 1 by omega) with eq | eq
    · rw [eq, Nat.sub_self, Nat.zero_mul]
      omega
    · rw [show r.1 - r.2 = 1 by omega, Nat.one_mul]
      exact ⟨fun hb => ⟨eq, hb⟩, And.right⟩

/-- Apply the diagonal entry rule to the two parity sums. The same
threshold identity works with additional integer lengths in the list. -/
theorem entry_bits (c : Nat) (xs : List Row) (h : Valid xs) (lengths : List Nat)
    (present : (totals c xs).1 ∈ lengths) :
    RootFlag.entry lengths (totals c xs).1 -
      RootFlag.entry lengths (totals c xs).2 = bits xs := by
  have gap := balance c xs h
  have small := bits_le_one xs h
  rw [RootFlag.entry_gap lengths _ _ present (by omega) (by omega)]
  omega

theorem readout (xs : List Row) (h : Valid xs) (lengths : List Nat)
    (present : (totals 1 xs).1 ∈ lengths) :
    RootFlag.entry lengths (totals 1 xs).1 - RootFlag.entry lengths (totals 1 xs).2 =
      (totals 0 xs).1 - (totals 0 xs).2 := by
  rw [entry_bits 1 xs h lengths present, balance 0 xs h]
  omega

/-- Squared lengths of all tensor axes, with one padding unit per factor. -/
def axes : List Row → List Nat
  | [] => [1]
  | r :: xs =>
    let tail := axes xs
    tail.map (fun x => (1 + r.1) * x) ++ tail.map (fun x => (1 + r.2) * x)

def allRetained : List Row → Nat
  | [] => 1
  | r :: xs => (1 + r.1) * allRetained xs

def ties : List Row → Nat
  | [] => 0
  | r :: xs => if r.1 = r.2 then ties xs + 1 else ties xs

theorem top (xs : List Row) (h : Valid xs) :
    0 < allRetained xs ∧ ∀ x ∈ axes xs, x ≤ allRetained xs := by
  induction xs with
  | nil => simp [axes, allRetained]
  | cons r xs ih =>
    obtain ⟨pos, bound⟩ := ih (tail_valid h)
    have hr := h r (by simp)
    rw [allRetained, axes]
    refine ⟨Nat.mul_pos (by omega) pos, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with first | second
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp first
      exact Nat.mul_le_mul_left _ (bound y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp second
      exact Nat.mul_le_mul (by omega) (bound y hy)

private theorem scaled_count (ys : List Nat) (k m : Nat) (hk : 0 < k) :
    (ys.map (fun y => k * y)).count (k * m) = ys.count m := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons]
    by_cases eq : y = m
    · rw [eq, List.count_cons_self, List.count_cons_self, ih]
    · have ne : k * y ≠ k * m := fun e => eq (Nat.mul_left_cancel hk e)
      rw [List.count_cons_of_ne ne, List.count_cons_of_ne eq, ih]

/-- Every tied factor doubles the number of axes of largest squared length. -/
theorem top_count (xs : List Row) (h : Valid xs) :
    (axes xs).count (allRetained xs) = 2 ^ ties xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    have tail := ih (tail_valid h)
    have hr := h r (by simp)
    by_cases eq : r.1 = r.2
    · simp only [axes, allRetained, ties, ite_eq_left eq, List.count_append]
      rw [← eq, scaled_count _ _ _ (by omega), tail, Nat.two_pow_succ]
    · obtain ⟨pos, bound⟩ := top xs (tail_valid h)
      have empty : (1 + r.1) * allRetained xs ∉ (axes xs).map (fun x => (1 + r.2) * x) := by
        intro hit
        obtain ⟨y, hy, exactHit⟩ := List.mem_map.mp hit
        have lt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (1 + r.2) (bound y hy))
          (Nat.mul_lt_mul_of_pos_right (show 1 + r.2 < 1 + r.1 by omega) pos)
        omega
      simp only [axes, allRetained, ties, ite_eq_right eq, List.count_append]
      rw [List.count_eq_zero_of_not_mem empty, Nat.add_zero, scaled_count _ _ _ (by omega), tail]

end Sieve.TensorReadout
