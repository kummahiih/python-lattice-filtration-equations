import LatticeFiltration.Sieve.Complement

/-!
Exact symbolic simulation of the state preparation circuit of
Alok Shukla and Prakash Vedula, Quantum Information Processing 23 (2024),
38, doi:10.1007/s11128-024-04258-4. See Algorithm 1 and (2.2)–(2.4)
of arXiv:2306.11747v2.

An amplitude is a finite sum of signed square roots of rational numbers.
A gate acts on both inputs in each pair, with the appropriate signs,
even when the invariant will show that one input is empty. Concatenation
is formal addition. Multiplying signed radicals uses xor on signs and
ordinary multiplication on the radicands. No cancellation rule is needed.
All amplitudes are in units of 1/sqrt(M), so the initial term sqrt(M)
represents amplitude 1. Labels are naturals, zero-extended outside the
register. The algorithm touches only positions of the available bits.
-/

namespace Sieve.Circuit

/-- A list means a sum of signed square roots. The Bool is the minus sign.
All radicands on the circuit path are nonnegative. The empty list is zero.
An overall factor 1/sqrt(M) is suppressed throughout this computation. -/
abbrev Amp := List (Bool × Rat)
abbrev State := Nat → Amp
def pos (a b : Nat) : Amp := [(false, (a : Rat) / b)]
def scale (neg : Bool) (a b : Nat) (xs : Amp) : Amp :=
  xs.map (fun x => (xor neg x.1, x.2 * ((a : Rat) / b)))

def block (a w : Nat) (v : Amp) : State :=
  fun j => if a ≤ j ∧ j < a+w then v else []

def add (f g : State) : State := fun j => f j ++ g j

def flip (l : Nat) (f : State) : State :=
  fun j => if j.testBit l then f (j - 2^l) else f (j + 2^l)

/-- Apply H at position l whenever the control predicate is true. -/
def hadamard (l : Nat) (ctrl : Nat → Bool) (f : State) : State :=
  fun j => if ctrl j then
    if j.testBit l then
      scale false 1 2 (f (j-2^l)) ++ scale true 1 2 (f j)
    else
      scale false 1 2 (f j) ++ scale false 1 2 (f (j+2^l))
  else f j

/-- Apply the negative-angle Y rotation with cos² = a/(a+b),
sin² = b/(a+b) and negative sine. -/
def rotate (l : Nat) (ctrl : Nat → Bool) (a b : Nat) (f : State) : State :=
  fun j => if ctrl j then
    if j.testBit l then
      scale true b (a+b) (f (j-2^l)) ++ scale false a (a+b) (f j)
    else
      scale false a (a+b) (f j) ++ scale false b (a+b) (f (j+2^l))
  else f j

def weight (ls : List Nat) : Nat := (ls.map (fun n => 2^n)).sum
def xs (ls : List Nat) (f : State) : State := ls.foldr flip f
def initial (m : Nat) : State := block 0 1 (pos m 1)
end Sieve.Circuit

/-! Bit positions in aligned dyadic blocks and their paired labels. -/
namespace Sieve.Circuit

private theorem relativeBit (j a l : Nat) (ha : 2^(l+1) ∣ a)
    (hj : a ≤ j ∧ j < a + 2^(l+1)) :
    j.testBit l = (j-a).testBit l := by
  have bound : j-a < 2^(l+1) := by omega
  obtain ⟨q, rfl⟩ := ha
  have h := Nat.testBit_two_pow_mul_add q bound l
  rw [Nat.add_sub_of_le hj.1, ite_eq_left (Nat.lt_succ_self l)] at h
  exact h

theorem bitLow (j a l : Nat) (ha : 2^(l+1) ∣ a)
    (hj : a ≤ j ∧ j < a + 2^l) : j.testBit l = false := by
  have le : 2^l ≤ 2^(l+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [relativeBit j a l ha (by omega)]
  exact Nat.testBit_lt_two_pow (by omega)

theorem bitHigh (j a l : Nat) (ha : 2^(l+1) ∣ a)
    (hj : a + 2^l ≤ j ∧ j < a + 2^(l+1)) : j.testBit l = true := by
  rw [relativeBit j a l ha (by omega)]
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)

theorem bitEnough (j l : Nat) (hj : j.testBit l = true) : 2^l ≤ j :=
  Nat.ge_two_pow_of_testBit hj

theorem bitMinus (j l : Nat) (hj : j.testBit l = true) :
    (j - 2^l).testBit l = false := by
  have h := Nat.testBit_two_pow_add_eq (j - 2^l) l
  rw [Nat.add_sub_of_le (bitEnough j l hj), hj] at h
  simpa using h.symm

theorem bitPlus (j l : Nat) (hj : j.testBit l = false) :
    (j + 2^l).testBit l = true := by
  rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hj]
  rfl

end Sieve.Circuit

/-! Initial Pauli X gates on the selected binary positions. -/
namespace Sieve.Circuit

theorem weight_cons (l : Nat) (ls : List Nat) :
    weight (l :: ls) = 2^l + weight ls := by
  simp [weight]

theorem weight_dvd (k : Nat) (ls : List Nat) (h : ∀ l ∈ ls, k ≤ l) :
    2^k ∣ weight ls := by
  induction ls with
  | nil => simp [weight]
  | cons l ls ih =>
    rw [weight_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (h l (by simp)))
      (ih (fun t ht => h t (List.mem_cons_of_mem l ht)))

/-- Setting a zero bit produces no carry into any other position. -/
theorem bitIndependent (i r s : Nat) (h : r ≠ s) (hi : i.testBit r = false) :
    (i + 2^r).testBit s = i.testBit s := by
  by_cases hs : s < r
  · rw [Nat.add_comm]
    exact Nat.testBit_two_pow_add_gt hs i
  have high : ¬ s < r+1 := by omega
  have rem := Nat.mod_lt i (Nat.two_pow_pos (r+1))
  have small : i % 2^(r+1) < 2^r := by
    apply Classical.byContradiction
    intro hlo
    have hit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (Nat.le_of_not_gt hlo) rem
    simp [hi] at hit
  have next : i % 2^(r+1) + 2^r < 2^(r+1) := by
    rw [Nat.pow_succ 2 r] at small ⊢
    omega
  have old := Nat.testBit_two_pow_mul_add (i / 2^(r+1)) rem s
  have new := Nat.testBit_two_pow_mul_add (i / 2^(r+1)) next s
  have split := Nat.mod_add_div i (2^(r+1))
  rw [Nat.add_comm] at split
  rw [split, ite_eq_right high] at old
  rw [← Nat.add_assoc, split, ite_eq_right high] at new
  exact new.trans old.symm

private theorem flip_singleton (l a : Nat) (v : Amp) (ha : 2^(l+1) ∣ a) :
    flip l (block a 1 v) = block (2^l + a) 1 v := by
  have low := bitLow a a l ha ⟨Nat.le_refl _, by have := Nat.two_pow_pos l; omega⟩
  have high := bitPlus a l low
  funext j
  unfold flip block
  by_cases hj : j.testBit l = true
  · rw [ite_eq_left hj]
    have := bitEnough j l hj
    split <;> split <;> first | rfl | omega
  · rw [ite_eq_right hj]
    have off : j + 2^l ≠ a := by
      intro he
      have hbit := bitPlus j l (by simpa using hj)
      rw [he, low] at hbit
      contradiction
    have miss : j ≠ a + 2^l := by
      rintro rfl
      contradiction
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Larger positions are flipped first. Their sum is aligned at the
next smaller position, so each gate sets one previously empty bit. -/
theorem xs_initial (m : Nat) (ls : List Nat) (h : ls.Pairwise (· < ·)) :
    xs ls (initial m) = block (weight ls) 1 (pos m 1) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp h
    change flip l (xs ls (initial m)) = _
    rw [ih ht, weight_cons]
    exact flip_singleton l _ _ (weight_dvd (l+1) ls hl)

end Sieve.Circuit

/-! Every positive target size supplies an ordered list of bit positions. -/
namespace Sieve.Circuit

private theorem shifted_weight (ls : List Nat) :
    weight (ls.map Nat.succ) = 2 * weight ls := by
  induction ls with
  | nil => simp [weight]
  | cons l ls ih =>
    rw [List.map_cons, weight_cons, ih, weight_cons, Nat.mul_add,
      Nat.pow_succ, Nat.mul_comm (2^l)]

/-- Expand the positive quotient by two, shift its positions up by one,
and prepend position zero exactly when the target is odd. -/
theorem binary_expansion (m : Nat) (hm : 0 < m) :
    ∃ (l : Nat) (ls : List Nat), (l :: ls).Pairwise (· < ·) ∧ weight (l :: ls) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases one : m = 1
    · exact ⟨0, [], by simp, by simp [weight, one]⟩
    obtain ⟨l, ls, ordered, hw⟩ :=
      ih (m/2) (Nat.div_lt_self hm (by decide)) (by omega)
    have sorted : ((l :: ls).map Nat.succ).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact ordered.imp (fun h => Nat.succ_lt_succ h)
    have doubled := shifted_weight (l :: ls)
    rw [hw] at doubled
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · refine ⟨l.succ, ls.map Nat.succ, sorted, ?_⟩
      rw [List.map_cons] at doubled
      omega
    · refine ⟨0, (l :: ls).map Nat.succ, List.pairwise_cons.mpr ⟨?_, sorted⟩, ?_⟩
      · intro k hk
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
        exact Nat.succ_pos j
      · rw [weight_cons, doubled, Nat.pow_zero]
        omega

end Sieve.Circuit

namespace Sieve.Circuit

/-- Controlled Hadamard gates on consecutive bits from low to high. -/
def spread (l : Nat) (ctrl : Nat → Bool) : Nat → State → State
  | 0, f => f
  | k+1, f => hadamard (l+k) ctrl (spread l ctrl k f)

private theorem half_pos (n w : Nat) :
    scale false 1 2 (pos n w) = pos n (w*2) := by
  simp [scale, pos, Rat.div_def, Rat.inv_mul_rev]
  grind

/-- When controls agree at paired labels, the inactive summand cannot
contribute to an active output through its partner. -/
private theorem had_off_add (l : Nat) (ctrl : Nat → Bool) (f g : State)
    (hoff : ∀ j, g j ≠ [] → ctrl j = false)
    (same : ∀ i j : Nat, i.testBit l = false → j = i + 2^l → ctrl i = ctrl j) :
    hadamard l ctrl (add f g) = add (hadamard l ctrl f) g := by
  have empty : ∀ i, ctrl i = true → g i = [] := by
    intro i hi
    by_cases h : g i = []
    · exact h
    · have h' := hoff i h
      rw [hi] at h'
      contradiction
  funext j
  cases hc : ctrl j with
  | false => simp [hadamard, add, hc]
  | true =>
    cases hj : j.testBit l with
    | false =>
      have hs := same j (j + 2^l) hj rfl
      simp [hadamard, add, hc, hj, empty j hc, empty _ (hs.symm.trans hc)]
    | true =>
      have hs := same (j - 2^l) j (bitMinus j l hj) (Nat.sub_add_cancel (bitEnough j l hj)).symm
      simp [hadamard, add, hc, hj, empty j hc, empty _ (hs.trans hc)]

/-- A positive block aligned at a full pair boundary doubles its width.
Before the gate every occupied label has its target bit clear. -/
private theorem had_block (l t n : Nat) (ctrl : Nat → Bool) (ht : 2^(l+1) ∣ t)
    (hon : ∀ j, t ≤ j → j < t + 2^(l+1) → ctrl j = true) :
    hadamard l ctrl (block t (2^l) (pos n (2^l))) =
      block t (2^(l+1)) (pos n (2^(l+1))) := by
  funext j
  have dbl := Nat.pow_succ 2 l
  have low := fun x => bitLow x t l ht
  have high := bitHigh j t l ht
  cases hc : ctrl j with
  | false =>
    have outside : ¬ (t ≤ j ∧ j < t + 2^(l+1)) := by
      intro hj
      exact Bool.false_ne_true (hc.symm.trans (hon j hj.1 hj.2))
    have out : ¬ (t ≤ j ∧ j < t + 2^l) := by omega
    simp [hadamard, block, hc, out, outside]
  | true =>
    cases hj : j.testBit l with
    | false =>
      have out : ¬ (t ≤ j + 2^l ∧ j + 2^l < t + 2^l) := by
        intro h
        exact Bool.false_ne_true ((low _ h).symm.trans (bitPlus j l hj))
      have hi : ¬ (t + 2^l ≤ j ∧ j < t + 2^(l+1)) := by
        intro h
        exact Bool.false_ne_true (hj.symm.trans (high h))
      have eq : (t ≤ j ∧ j < t + 2^(l+1)) ↔ (t ≤ j ∧ j < t + 2^l) := by omega
      simp only [hadamard, hc, hj, block, eq, ite_eq_right out, ↓reduceIte, Bool.false_eq_true]
      split
      · rw [half_pos, dbl]
        rfl
      · rfl
    | true =>
      have out : ¬ (t ≤ j ∧ j < t + 2^l) := by
        intro h
        exact Bool.false_ne_true ((low _ h).symm.trans hj)
      have ge := bitEnough j l hj
      have eq : (t ≤ j ∧ j < t + 2^(l+1)) ↔ (t ≤ j-2^l ∧ j-2^l < t + 2^l) := by omega
      simp only [hadamard, hc, hj, block, eq, ite_eq_right out, ↓reduceIte]
      split
      · rw [half_pos, dbl]
        rfl
      · rfl

/-- A chain of k controlled Hadamards extends the block through k more
bits and leaves the disjoint inactive state g unchanged. -/
theorem spread_block (l k t n : Nat) (ctrl : Nat → Bool) (g : State)
    (ht : 2^(l+k) ∣ t)
    (hon : ∀ j, t ≤ j → j < t + 2^(l+k) → ctrl j = true)
    (hoff : ∀ j, g j ≠ [] → ctrl j = false)
    (same : ∀ i j r, l ≤ r → r < l+k → i.testBit r = false → j = i + 2^r → ctrl i = ctrl j) :
    spread l ctrl k (add (block t (2^l) (pos n (2^l))) g) =
      add (block t (2^(l+k)) (pos n (2^(l+k)))) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l+k ≤ l+(k+1))
    have div := Nat.pow_dvd_pow 2 (by omega : l+k ≤ l+(k+1))
    have prev := ih (Nat.dvd_trans div ht)
      (fun j hj h => hon j hj (by omega))
      (fun i j r h h' => same i j r h (by omega))
    rw [spread, prev, had_off_add _ _ _ _ hoff
      (fun i j => same i j (l+k) (by omega) (by omega)), had_block (l+k) t n ctrl ht hon, Nat.add_assoc l k 1]

/-- Uncontrolled version with no inactive summand. -/
theorem spread_full (l k t n : Nat) (ht : 2^(l+k) ∣ t) :
    spread l (fun _ => true) k (block t (2^l) (pos n (2^l))) =
      block t (2^(l+k)) (pos n (2^(l+k))) := by
  have empty (f : State) : add f (fun _ => []) = f := by funext j; simp [add]
  simpa only [empty] using spread_block l k t n (fun _ => true) (fun _ => []) ht
    (fun _ _ _ => rfl) (fun _ h => False.elim (h rfl)) (fun _ _ _ _ _ _ _ => rfl)

end Sieve.Circuit

namespace Sieve.Circuit

private theorem scale_ratio (a b c : Nat) (hb : 0 < b) :
    scale false a b (pos b c) = pos a c := by
  have hn : (b : Rat) ≠ 0 := by simp; omega
  have hh := Rat.mul_inv_cancel _ hn
  simp only [scale, pos, List.map_cons, List.map_nil, Bool.false_xor, Rat.div_def]
  have h : (b : Rat) * (c : Rat)⁻¹ * ((a : Rat) * (b : Rat)⁻¹) = (a : Rat) * (c : Rat)⁻¹ := by grind
  rw [h]

theorem pos_self (n : Nat) (hp : 0 < n) : pos n n = pos 1 1 := by
  have hn : (n : Rat) ≠ 0 := by simp; omega
  unfold pos
  rw [Rat.div_def, Rat.mul_inv_cancel _ hn]
  rw [Rat.div_def, Rat.mul_inv_cancel _ (by simp)]

/-- At the target bit k the two blocks initially occupy the high input
only. The first is rotated and the second is left alone. -/
theorem rotation_blocks (l k t e : Nat) (ctrl : Nat → Bool)
    (ht : 2^(k+1) ∣ t) (he : 2^l + e ≤ 2^k)
    (hon : ∀ j, t+2^k ≤ j → j < t+2^k+2^l → ctrl j = true)
    (hoff : ∀ j, t+2^k+2^l ≤ j → j < t+2^k+2^l+e → ctrl j = false)
    (same : ∀ j, j.testBit k = false → ctrl j = ctrl (j + 2^k)) :
    rotate k ctrl (2^l) (2^k+t)
      (add (block (t+2^k) (2^l) (pos (2^l+(2^k+t)) (2^l)))
        (block (t+2^k+2^l) e (pos 1 1))) =
    add (block t (2^l) (pos (2^k+t) (2^l)))
      (block (t+2^k) (2^l+e) (pos 1 1)) := by
  have lo (x : Nat) (h : t ≤ x ∧ x < t+2^l) : x.testBit k = false :=
    bitLow x t k ht (by omega)
  have hi (x : Nat) (h : t+2^k ≤ x ∧ x < t+2^k+2^l+e) : x.testBit k = true :=
    bitHigh x t k ht (by rw [Nat.pow_succ]; omega)
  let f := add (block (t+2^k) (2^l) (pos (2^l+(2^k+t)) (2^l)))
        (block (t+2^k+2^l) e (pos 1 1))
  have empty (x : Nat) (hx : x.testBit k = false) : f x = [] := by
    have ne : ¬(t+2^k ≤ x ∧ x < t+2^k+2^l+e) := fun h => by rw [hi x h] at hx; contradiction
    have ha : ¬ (t+2^k ≤ x ∧ x < t+2^k+2^l) := fun h => ne ⟨h.1, by omega⟩
    have hb : ¬ (t+2^k+2^l ≤ x ∧ x < t+2^k+2^l+e) := fun h => ne ⟨Nat.le_trans (Nat.le_add_right _ _) h.1, h.2⟩
    simp [f, add, block, ha, hb]
  have hp := Nat.two_pow_pos l
  have reduce := scale_ratio (2^k+t) (2^l+(2^k+t)) (2^l) (by omega)
  have retain := scale_ratio (2^l) (2^l+(2^k+t)) (2^l) (by omega)
  rw [pos_self _ hp] at retain
  funext j
  change rotate k ctrl (2^l) (2^k+t) f j = _
  cases h : j.testBit k with
  | false =>
    have ne : ¬(t+2^k ≤ j ∧ j < t+2^k+(2^l+e)) := fun hj => by
      rw [hi j (by omega)] at h; contradiction
    simp only [rotate, h, Bool.false_eq_true, ↓reduceIte, empty j h, add, block,
      ite_eq_right ne, List.append_nil, show scale false (2^l) (2^l+(2^k+t)) [] = [] by rfl,
      List.nil_append, same j h]
    by_cases c : ctrl (j+2^k) = true
    · have off : ¬ (t+2^k+2^l ≤ j+2^k ∧ j+2^k < t+2^k+2^l+e) :=
        fun q => by rw [hoff _ q.1 q.2] at c; contradiction
      simp only [ite_eq_left c, f, add, block, ite_eq_right off, List.append_nil]
      by_cases hj : t ≤ j ∧ j < t+2^l
      · rw [ite_eq_left hj, ite_eq_left (show t+2^k ≤ j+2^k ∧ j+2^k < t+2^k+2^l by omega), reduce]
      · rw [ite_eq_right hj, ite_eq_right (show ¬(t+2^k ≤ j+2^k ∧ j+2^k < t+2^k+2^l) by omega)]
        rfl
    · rw [ite_eq_right c, ite_eq_right (show ¬ (t ≤ j ∧ j < t+2^l) from
        fun hj => c (hon _ (by omega) (by omega)))]
  | true =>
    have ne : ¬(t ≤ j ∧ j < t+2^l) := fun hj => by rw [lo j hj] at h; contradiction
    simp only [rotate, h, ↓reduceIte, empty _ (bitMinus j k h), add, block,
      ite_eq_right ne, show scale true (2^k+t) (2^l+(2^k+t)) [] = [] by rfl, List.nil_append]
    by_cases hj : t+2^k ≤ j ∧ j < t+2^k+2^l
    · simp only [hon _ hj.1 hj.2, ↓reduceIte, f, add, block, ite_eq_left hj,
        ite_eq_right (show ¬ (t+2^k+2^l ≤ j ∧ j < t+2^k+2^l+e) by omega),
        ite_eq_left (show t+2^k ≤ j ∧ j < t+2^k+(2^l+e) by omega), List.append_nil, retain]
    · simp only [f, add, block, ite_eq_right hj, List.nil_append]
      by_cases hg : t+2^k+2^l ≤ j ∧ j < t+2^k+2^l+e
      · rw [ite_eq_left hg, ite_eq_left (show t+2^k ≤ j ∧ j < t+2^k+(2^l+e) by omega),
          hoff _ hg.1 hg.2]
        rfl
      · rw [ite_eq_right hg, ite_eq_right (show ¬(t+2^k ≤ j ∧ j < t+2^k+(2^l+e)) by omega)]
        split <;> rfl
end Sieve.Circuit

/-!
Shukla and Vedula, Algorithm 1, expressed using the increasing list of
set bit indices. Each block below is a proof invariant. The definition
of the circuit itself uses only the gates, their controls and the
classical bit positions of the requested length.
-/
namespace Sieve.Circuit

def allow (l e j : Nat) : Bool := if e = 0 then true else !(j.testBit l)
def low (k j : Nat) : Bool := !(j.testBit k)

/-- e is the sum of the bits already passed. The first rotation is
unconditional. All remaining rotations have a zero control on bit l. -/
def layers (l e : Nat) : List Nat → State → State
  | [], f => f
  | k :: ks, f =>
    let g := rotate k (allow l e) (2^l) (weight (k :: ks)) f
    layers k (2^l + e) ks (spread l (low k) (k-l) g)

/-- Run from |0> with the common factor 1/sqrt(M) suppressed. -/
def prepare (l : Nat) (ls : List Nat) : State :=
  let f := xs ls (initial (weight (l :: ls)))
  layers l 0 ls (spread 0 (fun _ => true) l f)

/-- The active block starts at t, the sum of the higher bits.
It is followed by e labels that already have their final amplitude. -/
def profile (l t e : Nat) : State :=
  add (block t (2^l) (pos (2^l+t) (2^l))) (block (t+2^l) e (pos 1 1))

theorem layer_step (l k t e : Nat) (hl : l < k) (he : e < 2^l)
    (ht : 2^(k+1) ∣ t) :
    spread l (low k) (k-l)
      (rotate k (allow l e) (2^l) (2^k+t) (profile l (2^k+t) e)) =
    profile k t (2^l+e) := by
  have fit := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ k by omega)
  have size : 2^l+e < 2^k := by rw [Nat.pow_succ] at fit; omega
  have base : 2^(l+1) ∣ t+2^k :=
    Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ht) (Nat.pow_dvd_pow 2 hl)
  have hon (j : Nat) (ha : t+2^k ≤ j) (hb : j < t+2^k+2^l) : allow l e j = true := by
    simp [allow, bitLow j _ l base ⟨ha,hb⟩]
  have hoff (j : Nat) (ha : t+2^k+2^l ≤ j) (hb : j < t+2^k+2^l+e) :
      allow l e j = false := by
    have ne : e ≠ 0 := by omega
    simp [allow, ne, bitHigh j _ l base ⟨ha, by rw [Nat.pow_succ]; omega⟩]
  have hs (j : Nat) (hj : j.testBit k = false) : allow l e j = allow l e (j+2^k) := by
    simp [allow, bitIndependent j k l (by omega) hj]
  unfold profile
  have go := rotation_blocks l k t e _ ht (by omega) hon hoff hs
  rw [Nat.add_comm (2^k) t] at go ⊢
  rw [go]
  have keq : l+(k-l) = k := by omega
  have expand := spread_block l (k-l) t (t+2^k) (low k)
    (block (t+2^k) (2^l+e) (pos 1 1))
    (by rw [keq]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ht)
    (by
      intro j ha hb
      rw [keq] at hb
      simp [low, bitLow j _ _ ht ⟨ha, hb⟩])
    (by
      intro j h
      have hh : t+2^k ≤ j ∧ j < t+2^k+(2^l+e) := by
        by_cases c : t+2^k ≤ j ∧ j < t+2^k+(2^l+e)
        · exact c
        · simp [block, c] at h
      simp [low, bitHigh j _ _ ht ⟨hh.1, by rw [Nat.pow_succ]; omega⟩])
    (by
      intro i j r _ hr hi eq
      rw [keq] at hr
      simp [low, eq, bitIndependent i r k (by omega) hi])
  rw [keq] at expand
  exact expand

theorem finish (l e : Nat) (ls : List Nat) (hs : (l :: ls).Pairwise (· < ·))
    (he : e < 2^l) :
    layers l e ls (profile l (weight ls) e) =
      block 0 (weight (l :: ls) + e) (pos 1 1) := by
  induction ls generalizing l e with
  | nil =>
    simp only [layers, profile, weight_cons, show weight [] = 0 by rfl,
      Nat.add_zero, Nat.zero_add, pos_self _ (Nat.two_pow_pos l)]
    funext j
    simp only [add, block, Nat.zero_add]
    split <;> split <;> split <;> first | rfl | omega
  | cons k ks ih =>
    obtain ⟨h, rest⟩ := List.pairwise_cons.mp hs
    have hl := h k (by simp)
    have ht := weight_dvd (k+1) ks (List.pairwise_cons.mp rest).1
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ k by omega)
    rw [Nat.pow_succ] at size
    rw [layers, weight_cons k ks, layer_step _ _ _ _ hl he ht, ih _ _ rest (by omega)]
    rw [weight_cons l (k :: ks), Nat.add_comm (2^l) (weight (k :: ks)), Nat.add_assoc]

/-- Every label, including those outside the interval, is accounted for.
The resulting list has exactly one positive unit term or is empty. -/
theorem prepare_uniform (l : Nat) (ls : List Nat) (hs : (l :: ls).Pairwise (· < ·)) :
    prepare l ls = block 0 (weight (l :: ls)) (pos 1 1) := by
  obtain ⟨h, rest⟩ := List.pairwise_cons.mp hs
  have ha := weight_dvd l ls (fun j hj => Nat.le_of_lt (h j hj))
  have start := spread_full 0 l (weight ls) (weight (l :: ls)) (by simpa using ha)
  rw [Nat.zero_add, Nat.pow_zero] at start
  have empty (f : State) (a : Nat) : add f (block a 0 (pos 1 1)) = f := by
    funext j
    simp [add, block, show ¬(a ≤ j ∧ j < a) by omega]
  have done := finish l 0 ls hs (Nat.two_pow_pos l)
  rw [profile, empty, Nat.add_zero, ← weight_cons] at done
  rw [prepare, xs_initial _ _ rest, start, done]

end Sieve.Circuit

namespace Sieve.Circuit
open Sieve.Walsh Sieve.Preparation Sieve.Complement

/-- All positive lengths are covered, using the single set bit case for
powers of two. The input of prepare is a bit list, never a target vector. -/
theorem arbitrary_length (m : Nat) (hm : 0 < m) :
    ∃ (l : Nat) (ls : List Nat), (l :: ls).Pairwise (· < ·) ∧
      weight (l :: ls) = m ∧ prepare l ls = block 0 m (pos 1 1) := by
  obtain ⟨l, ls, hs, hw⟩ := binary_expansion m hm
  exact ⟨l, ls, hs, hw, by rw [prepare_uniform _ _ hs, hw]⟩

theorem range_weight (d : Nat) : weight (List.range d) = 2^d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, Nat.pow_succ]
    unfold weight at *
    rw [List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := Nat.two_pow_pos d
    omega

/-- Set-bit positions 0 through d-1. Used only for d positive. -/
def mersenneGates (d : Nat) := prepare 0 ((List.range (d-1)).map Nat.succ)

theorem mersenne_uniform (d : Nat) (hd : 0 < d) :
    mersenneGates d = block 0 (2^d - 1) (pos 1 1) := by
  cases d with
  | zero => omega
  | succ d =>
    have hs := List.pairwise_lt_range (n := d+1)
    have hw := range_weight (d+1)
    rw [List.range_succ_eq_map] at hs hw
    unfold mersenneGates
    rw [Nat.add_sub_cancel, prepare_uniform _ _ hs, hw]

/-- Apply the tensor product of X gates by pulling back through the
bitwise permutation. The physical words considered have length d. -/
def walkerGates (d : Nat) (x : Word) : Amp :=
  mersenneGates d (value (flipBits x))

/-- The gate sequence has the same signed unit numerators as the
successful branch of the flag circuit. The equality is pointwise. -/
theorem from_gates (d : Nat) (hd : 0 < d) (x : Word) (hx : x.length = d) :
    walkerGates d x = (if x = zeroWord d then [] else pos 1 1) ∧
    walkerGates d x = (if branch d true x = 1 then pos 1 1 else []) := by
  have hb := flipped_amplitude d x hx
  rw [allX, interval] at hb
  rw [walkerGates, mersenne_uniform d hd, block]
  simp only [Nat.zero_le, true_and, Nat.zero_add]
  have proj := projected d x hx
  split <;> split <;> simp_all

/-- End-to-end equality of the normalized state. A common vector of
integer numerators describes every gate output and the accepted flag
branch. Its density includes every off-diagonal entry. -/
theorem gate_density (d : Nat) (hd : 0 < d) :
    ∃ f : Word → Int, mass d f = ((2^d - 1 : Nat) : Int) ∧ 0 < mass d f ∧
      (∀ x : Word, x.length = d →
        (walkerGates d x = [] ∧ f x = 0 ∨ walkerGates d x = pos 1 1 ∧ f x = 1)) ∧
      ∀ x y : Word, x.length = d → y.length = d →
        density d f x y = density d (branch d true) x y ∧
        density d f x y =
          if x = zeroWord d ∨ y = zeroWord d then 0 else 1 / ((2^d-1 : Nat) : Rat) := by
  refine ⟨branch d true, (masses d).2, (conditional_state d hd).1, ?_, ?_⟩
  · intro x hx
    rw [(from_gates d hd x hx).1, projected d x hx]
    split <;> simp
  · exact fun x y hx hy => ⟨rfl, (conditional_state d hd).2 x y hx hy⟩

theorem gate_origins (N n d i : Nat) (hn : 3 ≤ n) (hd : 0 < d)
    (count : N / n = 2^d - 1) :
    eligible N n i ↔
      ∃ x : Word, (x.length = d ∧ walkerGates d x = pos 1 1) ∧ origin n (value x) = i ∧
        ∀ y : Word, (y.length = d ∧ walkerGates d y = pos 1 1) → origin n (value y) = i → y = x := by
  have eq (x : Word) :
      (x.length = d ∧ walkerGates d x = pos 1 1) ↔
        (x.length = d ∧ branch d true x = 1) := by
    by_cases h : x.length = d
    · rw [(from_gates d hd x h).2]
      split <;> simp_all [pos]
    · simp [h]
  simpa only [eq] using prepared_origins N n d i hn hd count

end Sieve.Circuit
