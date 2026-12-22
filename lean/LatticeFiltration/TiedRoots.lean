import Std

/-!
Chapter CCVI. Finite-list recovery from a tied sieve root.
Use the larger multiples of each smaller endpoint to count undirected edges.
For an odd arrival at least three, the two equal reports have count (N/n)/2
each among 2*E(N) oriented edges. The arithmetic model starts from these
counts. See domain_iff for its interpretation as a rational observation.
-/

namespace LatticeFiltration.TiedRoots

def partialEdges (N m : Nat) : Nat :=
  ((List.range m).map fun i => N / (i + 1) - 1).sum

def E (N : Nat) : Nat := partialEdges N N

/-- The arithmetic test uses h = (N/n)/2. Its strict positivity and N ≥ 2n
follow from the three clauses when a,b,n are positive. -/
abbrev Hit (N n a b : Nat) : Prop :=
  0 < 2 * E N ∧ N / n = 2 * (N / n / 2) ∧ a * (2 * E N) = b * (N / n / 2)

def e (b : Nat) : Nat := 2 / Nat.gcd 2 b
def W (n a b : Nat) : Nat := 2 * n * a * e b
def T (b : Nat) : Nat := b * e b / 2

def Block (N n a b t : Nat) : Prop :=
  0 < t ∧ (∃ r, r < n ∧ N = W n a b * t + r) ∧ E N = T b * t

private theorem next (N m : Nat) :
    partialEdges N (m+1) = partialEdges N m + (N / (m+1) - 1) := by
  simp [partialEdges, List.range_succ]

private theorem partial_lt {N M : Nat} (hN : 0 < N) (h : N < M)
    (m : Nat) (hm : 0 < m) : partialEdges N m < partialEdges M m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [next, next]
    by_cases hz : m = 0
    · simp [hz, partialEdges]
      omega
    · have hq : N / (m+1) ≤ M / (m+1) := Nat.div_le_div_right (by omega)
      have := ih (by omega)
      omega

theorem E_strict {N M : Nat} (hN : 0 < N) (h : N < M) : E N < E M := by
  have bound : partialEdges M N ≤ partialEdges M M := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    unfold partialEdges
    rw [show List.range M = _ from congrArg List.range hj, List.range_add,
      List.map_append, List.sum_append]
    omega
  exact Nat.lt_of_lt_of_le (partial_lt hN h N hN) bound

private theorem frac {j d a b : Nat} (hd : 0 < d) (hb : 0 < b) :
    (j : Rat) / d = (a : Rat) / b ↔ j * b = a * d := by
  have cmp := Rat.divInt_eq_divInt_iff (n₁:=(j : Int)) (n₂:=(a : Int))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hb))
  simpa only [Rat.divInt_eq_div, Rat.intCast_natCast, ← Int.natCast_mul, Int.ofNat_inj] using cmp

/-- The arithmetic test is exactly the rational reading on its domain. -/
theorem domain_iff {N n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    Hit N n a b ↔ 2*n ≤ N ∧ N/n % 2 = 0 ∧
      ((N/n : Nat) : Rat) / ((4*E N : Nat) : Rat) = (a : Rat) / b := by
  constructor
  · rintro ⟨pos,row,eq⟩
    have qpos : 0 < N/n/2 := by
      have prod := Nat.mul_pos ha pos
      rw [eq] at prod
      exact (Nat.mul_pos_iff_of_pos_left hb).mp prod
    refine ⟨(Nat.le_div_iff_mul_le hn).mp (by omega), by omega, ?_⟩
    rw [frac (by omega : 0 < 4*E N) hb, row]
    grind
  · rintro ⟨ge,even,obs⟩
    have pos := E_strict (by decide : 0 < 1) (by omega : 1 < N)
    rw [frac (by omega : 0 < 4*E N) hb] at obs
    have row : N/n = 2 * (N/n/2) := by omega
    rw [row] at obs
    refine ⟨by omega,row,Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
    grind

private theorem parity (b : Nat) : 0 < e b ∧ 2 * T b = b * e b := by
  have two : Nat.gcd 2 b * e b = 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 b)
  have ep : 0 < e b := by
    by_cases h : e b = 0
    · rw [h, Nat.mul_zero] at two
      omega
    · omega
  have even : 2 ∣ b * e b := Nat.dvd_gcd_mul_iff_dvd_mul.mp ⟨1, by omega⟩
  exact ⟨ep, Nat.mul_div_cancel' even⟩

private theorem parametrize {a b h y : Nat} (ha : 0 < a) (red : Nat.Coprime a b)
    (eq : a * (2 * y) = b * h) : ∃ t, h = a * e b * t ∧ y = T b * t := by
  obtain ⟨k, hk⟩ := red.dvd_of_dvd_mul_left (show a ∣ b * h from ⟨_, eq.symm⟩)
  rw [hk, Nat.mul_left_comm b a] at eq
  have req := Nat.mul_left_cancel ha eq
  have dk : e b ∣ k := by
    have d : 2 ∣ Nat.gcd 2 b * k :=
      Nat.dvd_gcd_mul_iff_dvd_mul.mpr ⟨_, req.symm⟩
    obtain ⟨u,hu⟩ := d
    refine ⟨u, Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left b (by decide : 0 < 2)) ?_⟩
    rw [← Nat.mul_assoc, show Nat.gcd 2 b * e b = 2 from
      Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 b)]
    exact hu
  obtain ⟨t, ht⟩ := dk
  refine ⟨t, by rw [hk, ht, Nat.mul_assoc], Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
  rw [← Nat.mul_assoc, (parity b).2, req, ht, Nat.mul_assoc]

theorem W_lower {n a : Nat} (b : Nat) (ha : 0 < a) : 2*n ≤ W n a b := by
  exact Nat.le_trans (Nat.le_mul_of_pos_right (2*n) ha)
    (Nat.le_mul_of_pos_right _ (parity b).1)

/-- Complete block characterization. No assumption of block existence is needed. -/
theorem inversion {N n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (red : Nat.Coprime a b) : Hit N n a b ↔ ∃ t, Block N n a b t := by
  constructor
  · rintro ⟨pos, row, eq⟩
    obtain ⟨t, ht, hy⟩ := parametrize ha red eq
    have tp : 0 < t := by
      by_cases z : t = 0
      · rw [z, Nat.mul_zero] at hy
        omega
      · omega
    refine ⟨t, tp, ⟨N % n, Nat.mod_lt N hn, ?_⟩, hy⟩
    have div := Nat.mod_add_div N n
    rw [row, ht] at div
    unfold W
    grind
  · rintro ⟨t, ht, ⟨r, hr, hN⟩, hy⟩
    have row : N / n = 2 * (a * e b * t) := by
      rw [hN, show W n a b * t = n * (2 * (a * e b * t)) by unfold W; grind,
        Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
    have pos := Nat.mul_pos (Nat.mul_pos hb (parity b).1) ht
    unfold Hit
    rw [row, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hy, ← Nat.mul_assoc 2,
      (parity b).2]
    exact ⟨pos, rfl, by grind⟩

theorem block_order {N M n a b t u : Nat} (hn : 0 < n) (ha : 0 < a)
    (x : Block N n a b t) (y : Block M n a b u) (lt : N < M) : t < u := by
  obtain ⟨ht, ⟨r, _, hN⟩, hy⟩ := x
  have p := W_lower (n:=n) b ha
  have lo := Nat.le_mul_of_pos_right (W n a b) ht
  have h := E_strict (by omega : 0 < N) lt
  rw [hy, y.2.2] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem block_unique {N M n a b t : Nat} (hn : 0 < n) (ha : 0 < a)
    (x : Block N n a b t) (y : Block M n a b t) : N = M := by
  have h := block_order hn ha x y
  have k := block_order hn ha y x
  omega

/-- Distance in the ordinary integer metric for an ordered pair of hits. -/
theorem separation {N M n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (red : Nat.Coprime a b) (x : Hit N n a b) (y : Hit M n a b) (lt : N < M) :
    W n a b - n + 1 ≤ M - N ∧ n + 1 ≤ W n a b - n + 1 := by
  obtain ⟨t,xt⟩ := (inversion hn ha hb red).mp x
  obtain ⟨u,yu⟩ := (inversion hn ha hb red).mp y
  have ord := block_order hn ha xt yu lt
  have scale := Nat.mul_le_mul_left (W n a b) (show t+1 ≤ u from ord)
  rw [Nat.mul_succ] at scale
  obtain ⟨r, hr, hN⟩ := xt.2.1
  obtain ⟨s, _, hM⟩ := yu.2.1
  have := W_lower (n:=n) b ha
  omega

/-- A received integer cannot be within floor((W-n)/2) of two different hits. -/
theorem radius_unique {N M n a b R : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (red : Nat.Coprime a b) (x : Hit N n a b) (y : Hit M n a b)
    (hx : N - R + (R - N) ≤ (W n a b - n) / 2)
    (hy : M - R + (R - M) ≤ (W n a b - n) / 2) : N = M := by
  have h := separation hn ha hb red x y
  have k := separation hn ha hb red y x
  omega

theorem sharp_example : Hit 38 3 1 36 ∧ Hit 42 3 1 36 ∧
    42 - 38 = W 3 1 36 - 3 + 1 ∧ 42 - 38 = 3 + 1 ∧
    40 - 38 = 2 ∧ 42 - 40 = 2 := by decide +kernel

/-- XOR of the two seven-bit representations is exactly the bit with index 4. -/
theorem one_bit : Hit 64 5 1 72 ∧ Hit 80 5 1 72 ∧
    (64 : Nat) = 0b1000000 ∧ (80 : Nat) = 0b1010000 ∧
    ((64 : BitVec 7) ^^^ (80 : BitVec 7)) = (1 <<< 4 : BitVec 7) := by
  decide +kernel

#print axioms E_strict
#print axioms domain_iff
#print axioms W_lower
#print axioms inversion
#print axioms block_order
#print axioms block_unique
#print axioms separation
#print axioms radius_unique
#print axioms sharp_example
#print axioms one_bit
end LatticeFiltration.TiedRoots
