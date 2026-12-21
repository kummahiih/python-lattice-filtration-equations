import LatticeFiltration.Sieve.Origins

/-!
Projective real amplitudes. An integer vector f of positive squared mass
M represents the ket with entries f(x)/sqrt(M). Common scale cancels.
Entries of its density matrix and projective probabilities are rational.
Only the input column of the Hadamard transform and a flag permutation
are needed for the preparation. The final Walsh readout uses all rows.
-/
namespace Sieve.Preparation
open Sieve.Walsh

abbrev Vector := Word → Int

def mass (d : Nat) (f : Vector) : Int :=
  ((labels d).map (fun x => f x * f x)).sum

def density (d : Nat) (f : Vector) (x y : Word) : Rat :=
  (f x * f y : Int) / (mass d f : Rat)

/-- Numerator of H tensor d. Its common scale is 1/sqrt(2^d). -/
def had (d : Nat) (f : Vector) (s : Word) : Int :=
  ((labels d).map (fun x => sign s x * f x)).sum

def vacuum (d : Nat) (x : Word) : Int := if x = zeroWord d then 1 else 0
def mark (d : Nat) (x : Word) : Bool := decide (x ≠ zeroWord d)

/-- Reversible nonzero flag. The data word itself is never measured. -/
def flag (d : Nat) (x : Word) (b : Bool) : Bool := xor b (mark d x)

theorem flag_involutive (d : Nat) (x : Word) (b : Bool) :
    flag d x (flag d x b) = b := by
  unfold flag
  cases mark d x <;> cases b <;> rfl

/-- Start the flag in zero. Pull the amplitude back through the
permutation and select one outcome of the flag measurement. -/
def branch (d : Nat) (b : Bool) (x : Word) : Int :=
  if flag d x b = false then had d (vacuum d) x else 0

def probability (d : Nat) (b : Bool) : Rat :=
  (mass d (branch d b) : Rat) / (mass d (had d (vacuum d)) : Rat)

private theorem erase_head (d : Nat) :
    labels d = zeroWord d :: (labels d).erase (zeroWord d) := by
  have h : ∃ t, labels d = zeroWord d :: t := by
    induction d with
    | zero => exact ⟨[], rfl⟩
    | succ d ih =>
      obtain ⟨t, ht⟩ := ih
      rw [labels, ht]
      exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := h
  rw [ht, List.erase_cons_head]

private theorem residual (d : Nat) :
    zeroWord d ∉ (labels d).erase (zeroWord d) ∧
    ((labels d).erase (zeroWord d)).length = 2^d - 1 := by
  have h := labels_nodup d
  have h' := labels_length d
  rw [erase_head, List.nodup_cons] at h
  rw [erase_head, List.length_cons] at h'
  exact ⟨h.1, by omega⟩

private theorem sum_const_on (l : List Word) (f : Vector) (v : Int)
    (h : ∀ x ∈ l, f x = v) : (l.map f).sum = l.length * v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
        h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind

theorem had_vacuum (d : Nat) (s : Word) (hs : s.length = d) :
    had d (vacuum d) s = 1 := by
  unfold had
  rw [erase_head, List.map_cons, List.sum_cons, sum_const_on _ _ 0]
  · have h := sign_zero s
    rw [hs] at h
    simp [vacuum, h]
  · intro x hx
    have ne : x ≠ zeroWord d := fun he => (residual d).1 (he ▸ hx)
    simp [vacuum, ne]

theorem projected (d : Nat) (x : Word) (hx : x.length = d) :
    branch d true x = if x = zeroWord d then 0 else 1 := by
  by_cases h : x = zeroWord d <;> simp [branch, flag, mark, h, had_vacuum d x hx]

theorem masses (d : Nat) :
    mass d (had d (vacuum d)) = (2 : Int)^d ∧
    mass d (branch d true) = ((2^d - 1 : Nat) : Int) := by
  constructor
  · unfold mass
    rw [sum_const_on _ _ 1, labels_length]
    · simp
    · intro x hx
      simp [had_vacuum d x ((mem_labels x d).mp hx)]
  · unfold mass
    rw [erase_head, List.map_cons, List.sum_cons, sum_const_on _ _ 1, (residual d).2]
    · simp [projected d _ (by simp [zeroWord] : (zeroWord d).length = d)]
    · intro x hx
      have ne : x ≠ zeroWord d := fun he => (residual d).1 (he ▸ hx)
      have hm : x ∈ labels d := List.mem_of_mem_erase hx
      simp [projected d x ((mem_labels x d).mp hm), ne]

theorem success (d : Nat) :
    probability d true = ((2^d - 1 : Nat) : Rat) / (2 : Rat)^d := by
  unfold probability
  rw [(masses d).1, (masses d).2]
  simp [Rat.intCast_natCast]

/-- Includes off-diagonal entries, so this is a coherent pure state. -/
theorem conditional_state (d : Nat) (hd : 0 < d) :
    0 < mass d (branch d true) ∧
    ∀ x y : Word, x.length = d → y.length = d →
      density d (branch d true) x y =
      if x = zeroWord d ∨ y = zeroWord d then 0 else 1 / ((2^d-1 : Nat) : Rat) := by
  constructor
  · rw [(masses d).2]
    have h : 1 < 2^d := Nat.one_lt_pow (by omega) (by decide)
    omega
  · intro x y hx hy
    unfold density
    rw [(masses d).2, projected d x hx, projected d y hy]
    by_cases h : x = zeroWord d <;> by_cases k : y = zeroWord d <;> simp [h, k, Rat.intCast_natCast, Rat.div_def]

/-- Every surviving word has the same positive numerator. The second
Hadamard layer consequently reads precisely the punctured character sum. -/
theorem readout (s : Word) :
    had s.length (branch s.length true) s =
    if s = zeroWord s.length then (2 : Int)^s.length - 1 else -1 := by
  rw [← punctured_sum s]
  unfold had
  rw [erase_head s.length, List.erase_cons_head, List.map_cons, List.sum_cons]
  rw [projected _ _ (by simp [zeroWord] : (zeroWord s.length).length = s.length),
    ite_eq_left rfl, Int.mul_zero, Int.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have ne : x ≠ zeroWord s.length := fun he => (residual s.length).1 (he ▸ hx)
  have hm : x ∈ labels s.length := List.mem_of_mem_erase hx
  rw [projected _ _ ((mem_labels x s.length).mp hm), ite_eq_right ne, Int.mul_one]

/-- Joint probability that the flag accepts and the second Hadamard
measurement returns mask s, with both Hadamard scales included. -/
def jointReadout (s : Word) : Rat :=
  let v := had s.length (branch s.length true) s
  ((v*v : Int) : Rat) / ((2 : Rat)^s.length)^2

theorem nonzero_readout (s : Word) (hs : s ≠ zeroWord s.length) :
    jointReadout s = 1 / ((2 : Rat)^s.length)^2 := by
  unfold jointReadout
  rw [readout s, ite_eq_right hs]
  simp

theorem supported_iff (d : Nat) (x : Word) :
    x ∈ (labels d).erase (zeroWord d) ↔ x.length = d ∧ branch d true x = 1 := by
  rw [(labels_nodup d).mem_erase_iff, mem_labels]
  by_cases hx : x.length = d
  · rw [projected d x hx]
    split <;> simp_all
  · simp [hx]

/-- Accepted basis labels enumerate exactly the requested row. -/
theorem prepared_origins (N n d i : Nat) (hn : 3 ≤ n) (hd : 0 < d)
    (count : N / n = 2^d - 1) :
    eligible N n i ↔
      ∃ x : Word, (x.length = d ∧ branch d true x = 1) ∧ origin n (value x) = i ∧
        ∀ y : Word, (y.length = d ∧ branch d true y = 1) → origin n (value y) = i → y = x := by
  simpa only [supported_iff] using origin_bijection N n d i hn hd count

/-- The probability of a Hadamard mask given acceptance. The denominator
combines the accepted mass and the scale of the final Hadamard layer. -/
def givenSuccess (s : Word) : Rat :=
  let v := had s.length (branch s.length true) s
  ((v*v : Int) : Rat) / ((2 : Rat)^s.length * (mass s.length (branch s.length true) : Rat))

theorem conditional_readout (s : Word) (hd : 0 < s.length) :
    givenSuccess s = if s = zeroWord s.length then
      ((2^s.length - 1 : Nat) : Rat) / (2 : Rat)^s.length
    else 1 / ((2 : Rat)^s.length * ((2^s.length - 1 : Nat) : Rat)) := by
  have hp : 1 < 2 ^ s.length := Nat.one_lt_pow (by omega) (by decide)
  have he : (2 : Int)^s.length - 1 = ((2^s.length - 1 : Nat) : Int) := by
    rw [Int.natCast_sub (by omega), Int.natCast_pow]
    simp
  unfold givenSuccess
  rw [readout, (masses s.length).2]
  split
  · rw [he]
    simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, Rat.inv_mul_rev]
    have hn : ((2^s.length - 1 : Nat) : Rat) ≠ 0 := by
      intro hz
      have := Rat.natCast_eq_zero_iff.mp hz
      omega
    have h := Rat.mul_inv_cancel _ hn
    grind
  · simp [Rat.intCast_natCast]

private theorem parity_sum (n d : Nat) (odd : n % 2 = 1) (xs : List Word) :
    let row := xs.map (fun x => origin n (value x))
    (xs.map (sign (true :: zeroWord d))).sum =
      ((row.filter (fun i => i % 2 == 0)).length : Int) -
      ((row.filter (fun i => i % 2 == 1)).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, units_sign n d x odd, ih]
    rcases Nat.mod_two_eq_zero_or_one (origin n (value x)) with h | h <;>
      simp [h] <;> omega

/-- At a row with 2^(d+1)−1 origins, the units mask reads deleted minus
retained origins. The row lists every eligible origin once. -/
theorem parity_readout (N n d : Nat) (hn : 3 ≤ n) (odd : n % 2 = 1)
    (count : N / n = 2^(d+1) - 1) :
    let row := ((labels (d+1)).erase (zeroWord (d+1))).map (fun x => origin n (value x))
    let D : Int := (row.filter (fun i => i % 2 == 0)).length
    let R : Int := (row.filter (fun i => i % 2 == 1)).length
    row.Nodup ∧ (∀ i, i ∈ row ↔ eligible N n i) ∧
      had (d+1) (branch (d+1) true) (true :: zeroWord d) = D - R ∧ D - R = -1 := by
  dsimp only
  have inj : ∀ x ∈ (labels (d+1)).erase (zeroWord (d+1)),
      ∀ y ∈ (labels (d+1)).erase (zeroWord (d+1)),
        origin n (value x) = origin n (value y) → x = y := by
    intro x hx y hy eq
    obtain ⟨lx, px⟩ := (mem_punctured x (d+1)).mp hx
    obtain ⟨ly, py⟩ := (mem_punctured y (d+1)).mp hy
    exact value_injective (lx.trans ly.symm) (origin_injective n _ _ hn px py eq)
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((labels_nodup (d+1)).erase (zeroWord (d+1)))
    exact fun hx hy ne eq => ne (inj _ hx _ hy eq)
  · intro i
    rw [List.mem_map, origin_bijection N n (d+1) i hn (by omega) count]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl, fun y hy => inj y hy x hx⟩
    · rintro ⟨x, hx, eq, _⟩
      exact ⟨x, hx, eq⟩
  · have a := readout (true :: zeroWord d)
    have b := punctured_sum (true :: zeroWord d)
    have len : (true :: zeroWord d).length = d+1 := by simp [zeroWord]
    have ne : true :: zeroWord d ≠ zeroWord (d+1) := by simp [zeroWord, List.replicate_succ]
    rw [len, ite_eq_right ne] at a b
    rw [← parity_sum n d odd, a, b]
    exact ⟨rfl, rfl⟩

end Sieve.Preparation
