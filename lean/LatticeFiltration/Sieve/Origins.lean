import LatticeFiltration.Sieve.Walsh

/-!
Binary labels of the origins at an arrival with cofactor count 2^d−1.
Words start with their least significant bit. The Walsh sum uses exactly
the punctured list appearing in the bijection below.
-/
namespace Sieve.Walsh

/-- Binary value, with the units digit first. -/
def value : Word → Nat
  | [] => 0
  | a :: xs => (if a then 1 else 0) + 2 * value xs

theorem value_lt (x : Word) : value x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons a xs ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem value_zero (d : Nat) : value (zeroWord d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change value (false :: zeroWord d) = 0
    simp [value, ih]

theorem value_injective {x y : Word} (hlen : x.length = y.length)
    (heq : value x = value y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have len : xs.length = ys.length := Nat.succ.inj hlen
      rw [value, value] at heq
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
      · rw [ih len (by omega)]
      · omega
      · omega
      · rw [ih len (by omega)]

theorem value_surjective (h d : Nat) (bound : h < 2^d) :
    ∃ x : Word, x.length = d ∧ value x = h := by
  induction d generalizing h with
  | zero =>
    rw [Nat.pow_zero] at bound
    exact ⟨[], rfl, by simp [value]; omega⟩
  | succ d ih =>
    rw [Nat.pow_succ] at bound
    obtain ⟨xs, len, val⟩ := ih (h/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr bound)
    have decomp := Nat.div_add_mod h 2
    rcases Nat.mod_two_eq_zero_or_one h with hz | ho
    · exact ⟨false :: xs, by simp [len], by simp [value, val]; omega⟩
    · exact ⟨true :: xs, by simp [len], by simp [value, val]; omega⟩

theorem mem_punctured (x : Word) (d : Nat) :
    x ∈ (labels d).erase (zeroWord d) ↔ x.length = d ∧ 0 < value x := by
  rw [(labels_nodup d).mem_erase_iff, mem_labels]
  constructor
  · rintro ⟨ne, len⟩
    refine ⟨len, Nat.pos_of_ne_zero fun eq => ne ?_⟩
    exact value_injective (by simp [zeroWord, len]) (eq.trans (value_zero d).symm)
  · rintro ⟨len, pos⟩
    refine ⟨?_, len⟩
    intro eq
    rw [eq, value_zero] at pos
    omega

/-- Each positive integer below 2^d has exactly one d-bit nonzero label. -/
theorem value_bijection (h d : Nat) :
    (1 ≤ h ∧ h ≤ 2^d - 1) ↔
      ∃ x ∈ (labels d).erase (zeroWord d), value x = h ∧
        ∀ y ∈ (labels d).erase (zeroWord d), value y = h → y = x := by
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨x, len, val⟩ := value_surjective h d (by omega)
    refine ⟨x, (mem_punctured x d).mpr ⟨len, by omega⟩, val, ?_⟩
    intro y mem eq
    have yl := ((mem_punctured y d).mp mem).1
    exact value_injective (yl.trans len.symm) (eq.trans val.symm)
  · rintro ⟨x, mem, rfl, _⟩
    obtain ⟨len, pos⟩ := (mem_punctured x d).mp mem
    have lt := value_lt x
    rw [len] at lt
    omega

/-- Label one selects the hub. Higher labels select larger multiples of n. -/
def origin (n h : Nat) : Nat := if h = 1 then 1 else h*n

/-- Observed origins of arrival n in the graph on 1, …, N. -/
def eligible (N n i : Nat) : Prop := i ≤ N ∧ (i = 1 ∨ (n < i ∧ n ∣ i))

theorem origin_parity (n h : Nat) (odd : n % 2 = 1) : origin n h % 2 = h % 2 := by
  unfold origin
  split
  next one => rw [one]
  next => rw [Nat.mul_mod, odd, Nat.mul_one, Nat.mod_mod]

private theorem zero_sign (d : Nat) (x : Word) : sign (zeroWord d) x = 1 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a xs => exact ih xs

/-- For odd n the mask selecting the units bit gives −1 on odd origins
and +1 on even origins. A d+1 bit mask uses d trailing zeros. -/
theorem units_sign (n d : Nat) (x : Word) (odd : n % 2 = 1) :
    sign (true :: zeroWord d) x = if origin n (value x) % 2 = 1 then -1 else 1 := by
  rw [origin_parity n _ odd]
  cases x with
  | nil => rfl
  | cons a xs =>
    rw [value, sign, zero_sign]
    cases a <;> simp [Nat.add_mul_mod_self_left]

private theorem large_origin (n h : Nat) (hn : 3 ≤ n) (hh : 1 < h) :
    n < h*n := by
  have := Nat.mul_lt_mul_of_pos_right hh (by omega : 0 < n)
  rw [Nat.one_mul] at this
  exact this

theorem origin_injective (n u v : Nat) (hn : 3 ≤ n) (hu : 0 < u) (hv : 0 < v)
    (heq : origin n u = origin n v) : u = v := by
  unfold origin at heq
  split at heq <;> split at heq
  · omega
  · have := large_origin n v hn (by omega)
    omega
  · have := large_origin n u hn (by omega)
    omega
  · exact Nat.mul_right_cancel (by omega : 0 < n) heq

private theorem origin_image (N n i : Nat) (hn : 3 ≤ n) (hnN : n ≤ N) :
    eligible N n i ↔ ∃ h, (1 ≤ h ∧ h ≤ N / n) ∧ origin n h = i := by
  have pos : 0 < n := by omega
  constructor
  · rintro ⟨le, rfl | ⟨gt, hdiv⟩⟩
    · exact ⟨1, ⟨by decide, (Nat.le_div_iff_mul_le pos).mpr (by simpa)⟩, rfl⟩
    · obtain ⟨h, rfl⟩ := hdiv
      rw [Nat.mul_comm n h] at gt le ⊢
      have hh : 1 < h := Nat.lt_of_mul_lt_mul_right (by simpa using gt : 1*n < h*n)
      exact ⟨h, ⟨by omega, (Nat.le_div_iff_mul_le pos).mpr le⟩,
        by simp [origin, show h ≠ 1 by omega]⟩
  · rintro ⟨h, ⟨lo, hi⟩, rfl⟩
    by_cases one : h = 1
    · simp [one, eligible, origin]
      omega
    · rw [origin, ite_eq_right one]
      exact ⟨(Nat.le_div_iff_mul_le pos).mp hi, Or.inr
        ⟨large_origin n h hn (by omega), ⟨h, Nat.mul_comm h n⟩⟩⟩

/-- The nonzero d-bit labels enumerate the observed origins exactly once
at a row with floor(N/n) = 2^d−1. -/
theorem origin_bijection (N n d i : Nat) (hn : 3 ≤ n) (hd : 0 < d)
    (count : N / n = 2^d - 1) :
    eligible N n i ↔
      ∃ x ∈ (labels d).erase (zeroWord d), origin n (value x) = i ∧
        ∀ y ∈ (labels d).erase (zeroWord d), origin n (value y) = i → y = x := by
  have lt := Nat.one_lt_pow (by omega : d ≠ 0) (by decide : 1 < 2)
  have hnN : n ≤ N := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp (by omega : 1 ≤ N / n)
    simpa using this
  rw [origin_image N n i hn hnN, count]
  constructor
  · rintro ⟨h, bounds, rfl⟩
    obtain ⟨x, mem, val, unique⟩ := (value_bijection h d).mp bounds
    refine ⟨x, mem, by rw [val], ?_⟩
    intro y hy eq
    have pos := ((mem_punctured y d).mp hy).2
    exact unique y hy (origin_injective n _ _ hn pos bounds.1 eq)
  · rintro ⟨x, mem, rfl, _⟩
    obtain ⟨len, pos⟩ := (mem_punctured x d).mp mem
    have lt' := value_lt x
    rw [len] at lt'
    exact ⟨value x, by omega, rfl⟩

end Sieve.Walsh
