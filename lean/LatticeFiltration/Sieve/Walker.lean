import LatticeFiltration.Sieve.MeanSquare
import LatticeFiltration.Sieve.RootTower
import LatticeFiltration.Sieve.ShuklaVedula

/-!
Repeated two-walker observations of one fixed odd arrival. Each digit
is computed by taking square roots of ordered-pair counts on the actual
row, before reducing it to a parity statement. The graph size changes
at every step. A vanished row contributes no observation.
-/
namespace Sieve.Walker
open Sieve.MeanSquare

/-- d consecutive excesses of one, at successively halved graph sizes. -/
def allOnes : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | d+1, N, n => bit N n = 1 ∧ allOnes d (N/2) n

/-- The row disappears at the next scale after the d observations. -/
def completeRun (d N n : Nat) : Prop := allOnes d N n ∧ N / 2^d < n

/-- Reverse the halving step, reinstating an unmatched survivor. -/
def rebuild : Nat → Nat
  | 0 => 0
  | d+1 => 2 * rebuild d + 1

theorem reverse_step (N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    bit N n = 1 ↔ N / n = 2 * ((N/2)/n) + 1 := by
  rw [bit_eq N n hn ho, half_row]
  omega

theorem rebuild_eq (d : Nat) : rebuild d = 2^d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [rebuild, ih, Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega

/-- A prefix specifies only the low digits. -/
theorem all_ones_iff (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    allOnes d N n ↔ 2^d ∣ N/n + 1 := by
  induction d generalizing N with
  | zero => simp [allOnes]
  | succ d ih =>
    rw [allOnes, bit_eq _ _ hn ho, ih, half_row, Nat.pow_succ]
    constructor
    · rintro ⟨hb,w,hw⟩
      exact ⟨w, by rw [Nat.mul_right_comm]; omega⟩
    · rintro ⟨w,hw⟩
      rw [Nat.mul_right_comm] at hw
      exact ⟨by omega, w, by omega⟩

theorem row_gone_iff (d N n : Nat) (hn : 3 ≤ n) :
    N / 2^d < n ↔ N / n < 2^d := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), Nat.div_lt_iff_lt_mul (by omega : 0 < n)]
  rw [Nat.mul_comm n]

/-- Exactly d ones followed by disappearance characterize a Mersenne
row. A row still present with zero excess does not count as gone. -/
theorem walker_iff_mersenne (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    completeRun d N n ↔ N/n = 2^d - 1 := by
  rw [completeRun, all_ones_iff d N n hn ho, row_gone_iff d N n hn,
      ← Sieve.RootTower.mersenne_before_reset]
  constructor
  · rintro ⟨a,b⟩
    rwa [Nat.mod_eq_of_lt b] at a
  · intro h
    have := Nat.two_pow_pos d
    have b : N/n < 2^d := by omega
    exact ⟨by rwa [Nat.mod_eq_of_lt b], b⟩

/-- The reverse construction agrees with reconstruction directly
from the reports. This includes the empty initial row when d = 0. -/
theorem reconstruct (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (h : completeRun d N n) :
    readBits d N n = rebuild d ∧ rebuild d = N/n := by
  have bound := (row_gone_iff d N n hn).mp h.2
  rw [walker_reconstruction d N n hn ho bound, rebuild_eq,
      (walker_iff_mersenne d N n hn ho).mp h]
  exact ⟨rfl, rfl⟩

/-- The next increment of a nonempty all-ones prefix resets all its digits. -/
theorem next_reset (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (h : allOnes d N n) :
    Sieve.RootTower.weightedJump (N/n) d = -(rebuild d : Int) := by
  rw [Sieve.RootTower.weightedJump_reset, ite_eq_left ((all_ones_iff d N n hn ho).mp h),
      rebuild_eq, Int.natCast_sub (Nat.two_pow_pos d), Int.natCast_pow]
  simp
  omega

/-- The same observation supplies the count hypothesis of the deterministic
gate theorem, now without a separately assumed Mersenne length. -/
theorem observed_gate_origins (d N n i : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hd : 0 < d) (h : completeRun d N n) :
    Sieve.Walsh.eligible N n i ↔
      ∃ x : Sieve.Walsh.Word, (x.length = d ∧ Sieve.Circuit.walkerGates d x = Sieve.Circuit.pos 1 1) ∧
        Sieve.Walsh.origin n (Sieve.Walsh.value x) = i ∧
        ∀ y : Sieve.Walsh.Word, (y.length = d ∧ Sieve.Circuit.walkerGates d y = Sieve.Circuit.pos 1 1) →
          Sieve.Walsh.origin n (Sieve.Walsh.value y) = i → y = x :=
  Sieve.Circuit.gate_origins N n d i hn hd ((walker_iff_mersenne d N n hn ho).mp h)

/-- A nonnegative rational square root, specified without approximation. -/
def isRoot (q x : Rat) : Prop := 0 ≤ x ∧ x*x = q

/-- The probability of z equally likely ordered pairs among L² possibilities. -/
def pairProbability (z L : Nat) : Rat := (z : Rat) / ((L : Rat) * L)

private theorem unique_nonneg (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x*x = y*y) : x = y := by
  have prod : (x-y)*(x+y) = 0 := by grind
  rcases Rat.mul_eq_zero.mp prod with h | h <;> grind

/-- Equal reports with r eligible origins yield exactly the root r/L,
including when that class is empty. -/
theorem probability_root (r L : Nat) (hL : 0 < L) (x : Rat) :
    isRoot (pairProbability (r*r) L) x ↔ x = (r : Rat) / L := by
  have hp : 0 < (L : Rat) := Rat.natCast_pos.mpr hL
  have hn : 0 ≤ (r : Rat) / L := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have hs : pairProbability (r*r) L = ((r : Rat) / L) * ((r : Rat) / L) := by
    simp only [pairProbability, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
    grind
  rw [hs]
  constructor
  · rintro ⟨hx, he⟩
    exact unique_nonneg _ _ hx hn he
  · rintro rfl
    exact ⟨hn, rfl⟩

/-- Taking the two roots before subtraction recovers the count excess. -/
theorem recover_excess (r d L : Nat) (hL : 0 < L) (hr : d ≤ r) (x y : Rat)
    (hx : isRoot (pairProbability (r*r) L) x)
    (hy : isRoot (pairProbability (d*d) L) y) :
    (L : Rat) * (x-y) = ((r-d : Nat) : Rat) := by
  have nz : (L : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hL
  have rx : x * L = (r : Rat) := by
    rw [(probability_root r L hL x).mp hx, Rat.div_mul_cancel nz]
  have dy : y * L = (d : Rat) := by
    rw [(probability_root d L hL y).mp hy, Rat.div_mul_cancel nz]
  have hs : ((r-d : Nat) : Rat) + d = (r : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel hr]
  grind

/-- At the origin, a degree-weighted start followed by a uniform
choice among its neighbours gives one common directed edge weight. -/
theorem stationary_edge (degree L : Nat) (hd : 0 < degree) :
    ((degree : Rat) / L) * (1 / (degree : Rat)) = 1 / (L : Rat) := by
  have hn : (degree : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hd
  have := Rat.mul_inv_cancel _ hn
  simp only [Rat.div_def]
  grind

/-- Observation of a live row using nonnegative roots of the two exact
unconditional report probabilities with denominator L squared. -/
def rootOne (N n L : Nat) : Prop :=
  n ≤ N ∧ ∃ x y : Rat, isRoot (pairProbability (joint N n true true) L) x ∧
    isRoot (pairProbability (joint N n false false) L) y ∧
    (L : Rat) * (x-y) = 1

theorem root_one_iff (N n L : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hL : n ≤ N → 0 < L) :
    rootOne N n L ↔ bit N n = 1 := by
  let r := (reports N n true).length
  let d := (reports N n false).length
  obtain ⟨hr, hd⟩ := report_counts N n hn ho
  have le : d ≤ r := by unfold r d; omega
  have hb : bit N n = r-d := by rw [bit, report_root, report_root]
  simp only [rootOne, joint, pairs_length]
  constructor
  · rintro ⟨live,x,y,hx,hy,hxy⟩
    have read := recover_excess r d L (hL live) le x y hx hy
    rw [hb]
    have eq := read.symm.trans hxy
    exact Rat.natCast_inj.mp (show ((r-d : Nat) : Rat) = ((1 : Nat) : Rat) by simpa using eq)
  · intro h
    have live : n ≤ N := by
      by_cases yes : n ≤ N
      · exact yes
      · rw [bit_eq N n hn ho, Nat.div_eq_of_lt (by omega)] at h
        contradiction
    have hx := (probability_root r L (hL live) ((r : Rat)/L)).mpr rfl
    have hy := (probability_root d L (hL live) ((d : Rat)/L)).mpr rfl
    refine ⟨live,_,_,hx,hy,?_⟩
    rw [recover_excess r d L (hL live) le _ _ hx hy, ← hb, h]
    simp

/-- The denominator may change at each graph size. Termination requires
the absence of row n, not just equality of the two probabilities. -/
def rootRun (L : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, N, n => N < n
  | d+1, N, n => rootOne N n (L N) ∧ rootRun L d (N/2) n

theorem probability_run_iff (L : Nat → Nat) (d N n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    rootRun L d N n ↔ N / n = 2^d - 1 := by
  induction d generalizing N with
  | zero =>
    simp [rootRun, Nat.div_eq_zero_iff, show n ≠ 0 by omega]
  | succ d ih =>
    rw [rootRun, root_one_iff N n (L N) hn ho (hL N), ih, reverse_step N n hn ho,
        half_row, Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega

end Sieve.Walker
