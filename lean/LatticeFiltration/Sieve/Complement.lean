import LatticeFiltration.Sieve.Preparation

/-!
Shukla and Vedula, Algorithm 1 (arXiv:2306.11747, §2.1), prepares a
positive uniform interval. We take that output specification as the
input to the bit flips. We do not assume any axiom about a circuit.

Numerators have common positive scale. The physically relevant entries
at width d are the words of length d. Equality below preserves the
signed numerators, their squared mass, and every density entry.
-/
namespace Sieve.Complement
open Sieve.Walsh Sieve.Preparation

/-- Pauli X on each wire, in the same bit order as value. -/
def flipBits (x : Word) : Word := x.map Bool.not

theorem flip_length (x : Word) : (flipBits x).length = x.length := by
  simp [flipBits]

theorem flip_twice (x : Word) : flipBits (flipBits x) = x := by
  simp [flipBits, List.map_map, Function.comp_def]

theorem flip_value (x : Word) :
    value (flipBits x) + value x + 1 = 2^x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change value ((!b) :: flipBits x) + value (b :: x) + 1 = 2^(x.length+1)
    rw [value, value, Nat.pow_succ]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> omega

/-- Input interval 0,...,m-1 with all phases zero. -/
def interval (m : Nat) (x : Word) : Int := if value x < m then 1 else 0

/-- Pull the amplitude back along the inverse permutation, itself. -/
def allX (f : Word → Int) (x : Word) : Int := f (flipBits x)

theorem allX_twice (f : Word → Int) : allX (allX f) = f := by
  funext x
  simp [allX, flip_twice]

/-- At fixed width, precisely the positive Mersenne length takes the
initial interval to the consecutive labels 1 through m by this operation. -/
theorem exact_length_iff (d m : Nat) (hp : 0 < m) (hm : m < 2^d) :
    (∀ x : Word, x.length = d → allX (interval m) x =
      if 1 ≤ value x ∧ value x ≤ m then 1 else 0) ↔ m = 2^d - 1 := by
  constructor
  · intro h
    have hz : (zeroWord d).length = d := by simp [zeroWord]
    have hv := flip_value (zeroWord d)
    rw [hz, value_zero] at hv
    have hx := h (flipBits (zeroWord d)) ((flip_length _).trans hz)
    rw [allX, flip_twice, interval, value_zero, ite_eq_left hp] at hx
    split at hx <;> omega
  · intro eq x hx
    have hv := flip_value x
    rw [hx] at hv
    unfold allX interval
    split <;> split <;> omega

/-- Exact equality for each signed amplitude numerator, including zero. -/
theorem flipped_amplitude (d : Nat) (x : Word) (hx : x.length = d) :
    allX (interval (2^d - 1)) x = branch d true x := by
  have hv := flip_value x
  rw [hx] at hv
  rw [projected d x hx, allX, interval]
  by_cases hz : x = zeroWord d
  · rw [hz, value_zero] at hv
    rw [hz, ite_eq_left rfl, ite_eq_right (by omega)]
  · have pos : 0 < value x := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hz (value_injective (by simp [zeroWord, hx]) (by rw [value_zero]; omega))
    rw [ite_eq_right hz, ite_eq_left (by omega)]

theorem flipped_mass (d : Nat) :
    mass d (allX (interval (2^d - 1))) = mass d (branch d true) := by
  unfold mass
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [flipped_amplitude d x ((mem_labels x d).mp hx)]

/-- The state equality includes coherence and strictly positive mass. -/
theorem same_state (d : Nat) (hd : 0 < d) :
    let f := allX (interval (2^d - 1))
    0 < mass d f ∧ mass d f = ((2^d - 1 : Nat) : Int) ∧
    ∀ x y : Word, x.length = d → y.length = d →
      density d f x y = density d (branch d true) x y ∧
      density d f x y =
        if x = zeroWord d ∨ y = zeroWord d then 0 else 1 / ((2^d-1 : Nat) : Rat) := by
  dsimp only
  rw [flipped_mass]
  refine ⟨(conditional_state d hd).1, (masses d).2, ?_⟩
  intro x y hx hy
  have eq : density d (allX (interval (2^d - 1))) x y = density d (branch d true) x y := by
    unfold density
    rw [flipped_mass, flipped_amplitude d x hx, flipped_amplitude d y hy]
  exact ⟨eq, eq.trans ((conditional_state d hd).2 x y hx hy)⟩

/-- Each eligible graph origin has one and only one populated label. -/
theorem flipped_origins (N n d i : Nat) (hn : 3 ≤ n) (hd : 0 < d)
    (count : N / n = 2^d - 1) :
    let f := allX (interval (2^d - 1))
    eligible N n i ↔
      ∃ x : Word, (x.length = d ∧ f x = 1) ∧ origin n (value x) = i ∧
        ∀ y : Word, (y.length = d ∧ f y = 1) → origin n (value y) = i → y = x := by
  have eq (x : Word) :
      (x.length = d ∧ allX (interval (2^d - 1)) x = 1) ↔
        (x.length = d ∧ branch d true x = 1) := by
    by_cases h : x.length = d
    · rw [flipped_amplitude d x h]
    · simp [h]
  simpa only [eq] using prepared_origins N n d i hn hd count

end Sieve.Complement
