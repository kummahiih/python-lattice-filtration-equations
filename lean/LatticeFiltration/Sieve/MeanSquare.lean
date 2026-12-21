import Std.Tactic

/-! Finite counts for Section 2 of Moving sieve boundaries.

The declarations use edge counts for the original graph. Multiplying the
joint probabilities by the square of the total degree gives the ordered
pair counts below, by stationarity and independence. Those probabilistic
hypotheses and the analytic results are outside this module. -/
namespace Sieve.MeanSquare

/-- After pairing one odd cofactor with each even cofactor, at most one remains. -/
theorem row_excess (m : Nat) : (m + 1) / 2 - m / 2 = m % 2 := by
  omega

/-- Integer division of a cutoff by two before reading a row halves its length. -/
theorem half_row (N n : Nat) : N / 2 / n = N / n / 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2 n]

/-- Read the least significant bit and repeat on the smaller row. -/
def unpack : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, m => m % 2 + 2 * unpack j (m / 2)

/-- A finite collection of row excesses suffices to reconstruct the length. -/
theorem unpack_eq (j m : Nat) (h : m < 2 ^ j) : unpack j m = m := by
  induction j generalizing m with
  | zero =>
    have hm : m = 0 := by
      rw [Nat.pow_zero] at h
      omega
    rw [unpack, hm]
  | succ j ih =>
    rw [Nat.pow_succ] at h
    have hs : m / 2 < 2 ^ j := by omega
    rw [unpack, ih _ hs]
    omega

/-- Original divisibility graph before pruning. -/
abbrev Arrow (N i j : Nat) : Prop :=
  0 < i ∧ i < j ∧ j ≤ N ∧ i ∣ j

/-- At odd n ≥ 3 we observe the hub step and reverse steps along row n.
    This excludes the other proper divisors of n. -/
def Eligible (N n i : Nat) : Prop :=
  (i = 1 ∧ Arrow N 1 n) ∨ Arrow N n i

/-- For an eligible origin, the hub survives. A multiple survives precisely
    when row 2 does not claim it. -/
def retained (N i : Nat) : Bool :=
  decide (i = 1 ∨ ¬ Arrow N 2 i)

/-- Zero-based index j represents cofactor j+1. The first slot is the hub. -/
def origin (n j : Nat) : Nat :=
  if j = 0 then 1 else (j+1)*n

def origins (N n : Nat) : List Nat :=
  (List.range (N / n)).map (origin n)

private theorem above (n j : Nat) (hn : 3 ≤ n) (hj : j ≠ 0) : n < (j+1)*n := by
  have ha := Nat.mul_le_mul_right n (show 2 ≤ j+1 by omega)
  rw [Nat.two_mul] at ha
  omega

theorem mem_origins (N n i : Nat) (hn : 3 ≤ n) :
    i ∈ origins N n ↔ Eligible N n i := by
  have hp : 0 < n := by omega
  rw [origins, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hu := (Nat.le_div_iff_mul_le hp).mp (show j+1 ≤ N / n by omega)
    by_cases h : j = 0
    · subst j
      simp only [Nat.zero_add, Nat.one_mul] at hu
      exact Or.inl ⟨rfl, by decide, by omega, hu, Nat.one_dvd n⟩
    · rw [origin, ite_eq_right h]
      exact Or.inr ⟨hp, above n j hn h, hu, Nat.dvd_mul_left n (j+1)⟩
  · rintro (⟨rfl, _, _, hu, _⟩ | ⟨_, hi, hu, k, hk⟩)
    · refine ⟨0, List.mem_range.mpr ?_, rfl⟩
      exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using hu : 1*n ≤ N)
    · rw [Nat.mul_comm] at hk
      have hk2 : 2 ≤ k := by
        by_cases hb : 2 ≤ k
        · exact hb
        have hle := Nat.mul_le_mul_right n (show k ≤ 1 by omega)
        rw [Nat.one_mul] at hle
        omega
      have hkN := (Nat.le_div_iff_mul_le hp).mpr (show k*n ≤ N by omega)
      refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
      rw [origin, ite_eq_right (show k-1 ≠ 0 by omega), Nat.sub_add_cancel (by omega), ← hk]

theorem origins_nodup (N n : Nat) (hn : 3 ≤ n) : (origins N n).Nodup := by
  unfold origins List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hij he
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by omega
    rw [origin, ite_eq_left hi, origin, ite_eq_right hj] at he
    have := above n j hn hj
    omega
  by_cases hj : j = 0
  · rw [origin, ite_eq_right hi, origin, ite_eq_left hj] at he
    have := above n i hn hi
    omega
  rw [origin, ite_eq_right hi, origin, ite_eq_right hj] at he
  have := Nat.mul_right_cancel (by omega : 0 < n) he
  omega

theorem retained_iff (N n j : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hj : j < N / n) :
    retained N (origin n j) = true ↔ (j + 1) % 2 = 1 := by
  by_cases h : j = 0
  · subst j
    simp [retained, origin]
  rw [origin, ite_eq_right h, retained, decide_eq_true_eq]
  have hi := above n j hn h
  have hu := (Nat.le_div_iff_mul_le (show 0 < n by omega)).mp
    (show j+1 ≤ N / n by omega)
  unfold Arrow
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, ho, Nat.mul_one, Nat.mod_mod]
  omega

/-- A list of origins having one specified report, with no change of walk. -/
def reports (N n : Nat) (status : Bool) : List Nat :=
  (origins N n).filter (fun i => retained N i == status)

private theorem prefix_counts (N n m : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hm : m ≤ N / n) :
    let row := (List.range m).map (origin n)
    (row.filter (fun i => retained N i == true)).length = (m+1)/2 ∧
    (row.filter (fun i => retained N i == false)).length = m/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hr, hd⟩ := ih (by omega)
    have h := retained_iff N n m hn ho hm
    cases he : retained N (origin n m) <;>
      simp only [List.range_succ, List.map_append, List.filter_append, List.length_append,
        hr, hd, List.map_cons, List.map_nil, List.filter_cons, he] <;>
      simp_all <;> omega

theorem report_counts (N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    (reports N n true).length = (N/n+1)/2 ∧ (reports N n false).length = N/n/2 :=
  prefix_counts N n (N/n) hn ho (Nat.le_refl _)

/-- Independent ordered choices with replacement, including the same step twice. -/
def pairs (xs ys : List Nat) : List (Nat × Nat) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem pairs_length (xs ys : List Nat) : (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, List.flatMap_cons, List.length_append, List.length_map]
    unfold pairs at ih
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Number of ordered pairs of eligible steps arriving at n with reports a,b. -/
def joint (N n : Nat) (a b : Bool) : Nat :=
  (pairs (reports N n a) (reports N n b)).length

private theorem root_square (r : Nat) : Nat.sqrt (r*r) = r := by
  have ha := Nat.sqrt_le (r*r)
  have hb := Nat.lt_succ_sqrt (r*r)
  have hc := Nat.mul_self_lt_mul_self_iff.mp hb
  have hd : ¬ (r < Nat.sqrt (r*r)) :=
    fun h => (Nat.not_lt_of_le ha) (Nat.mul_self_lt_mul_self_iff.mpr h)
  omega

theorem report_root (N n : Nat) (a : Bool) :
    Nat.sqrt (joint N n a a) = (reports N n a).length := by
  rw [joint, pairs_length, root_square]

/-- Digit in edge units, computed solely from joint counts. -/
def bit (N n : Nat) : Nat :=
  Nat.sqrt (joint N n true true) - Nat.sqrt (joint N n false false)

theorem bit_eq (N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) : bit N n = N/n % 2 := by
  obtain ⟨hr, hd⟩ := report_counts N n hn ho
  rw [bit, report_root, report_root, hr, hd, row_excess]

/-- The matching count equals the differing count plus the bit. Writing
    this as an addition avoids relying on truncated natural subtraction. -/
theorem pair_excess (N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    joint N n true true + joint N n false false =
    joint N n true false + joint N n false true + bit N n := by
  obtain ⟨hr, hd⟩ := report_counts N n hn ho
  rw [bit_eq N n hn ho]
  simp only [joint, pairs_length]
  by_cases h : N/n % 2 = 0
  · rw [show (reports N n true).length = (reports N n false).length by omega, h, Nat.add_zero]
  · have hh : (reports N n true).length = (reports N n false).length + 1 := by omega
    rw [hh]
    simp only [Nat.succ_mul, Nat.mul_succ]
    omega

/-- Each successive observed bit uses a graph with half the cutoff. -/
def readBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j + 1, N, n => bit N n + 2 * readBits j (N/2) n

theorem readBits_eq (j N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    readBits j N n = unpack j (N/n) := by
  induction j generalizing N with
  | zero => rfl
  | succ j ih =>
    rw [readBits, bit_eq N n hn ho, ih, half_row, unpack]

/-- Recover the integer row length from a finite sequence of joint counts. -/
theorem walker_reconstruction (j N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hj : N/n < 2 ^ j) : readBits j N n = N/n := by
  rw [readBits_eq j N n hn ho, unpack_eq j (N/n) hj]

end Sieve.MeanSquare
