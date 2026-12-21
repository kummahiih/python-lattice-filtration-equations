import Std.Tactic

/-!
CCII. A root h/M is reported in units of 1/S. The lower halfway
point is included and the upper halfway point is excluded.
-/
namespace LatticeFiltration.RoundedRoots

def rounded (S M h : Nat) : Nat := (2*S*h + M) / (2*M)

theorem round_iff (S M h t : Nat) (hm : 0 < M) :
    rounded S M h = t ↔
      2*t*M ≤ 2*S*h + M ∧ 2*S*h + M < (2*t+2)*M := by
  have pos : 0 < 2*M := by omega
  have lo : 2*t*M = t*(2*M) := by rw [Nat.mul_comm 2 t, Nat.mul_assoc]
  have hi : (2*t+2)*M = (t+1)*(2*M) := by
    rw [← Nat.mul_assoc (t+1), show (t+1)*2 = 2*t+2 by omega]
  rw [rounded, lo, hi, ← Nat.le_div_iff_mul_le pos, ← Nat.div_lt_iff_lt_mul pos]
  omega

/-- Natural subtraction clips the lower endpoint at zero for tick zero. -/
def low (S M t : Nat) : Nat := ((2*t-1)*M + 2*S - 1) / (2*S)

def high (S M t : Nat) : Nat := ((2*t+1)*M - 1) / (2*S)

private theorem ceil_le (x d h : Nat) (hd : 0 < d) :
    (x + d - 1) / d ≤ h ↔ x ≤ h*d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/-- Both bounds are inclusive. The population capacity is a separate test. -/
theorem bounds_iff (S M h t : Nat) (hs : 0 < S) (hm : 0 < M) :
    rounded S M h = t ↔ low S M t ≤ h ∧ h ≤ high S M t := by
  have pos : 0 < 2*S := by omega
  rw [round_iff S M h t hm, low, high, ceil_le _ _ _ pos, Nat.le_div_iff_mul_le pos,
      Nat.sub_mul, Nat.one_mul, Nat.add_mul (2*t) 1, Nat.one_mul,
      Nat.add_mul (2*t) 2, Nat.mul_comm h (2*S)]
  omega

/-- A tied block uses one count for every label in the block. The
interval can incorporate both the reported tick and a metric reading. -/
structure Block where
  lo : Nat
  hi : Nat
  width : Nat

/-- Start with floor zero. Each later block must have a strictly larger
count. Unlabelled outcomes can absorb any remaining budget. -/
def Feasible : List Block → Nat → Nat → Prop
  | [], _, _ => True
  | b :: bs, floor, budget =>
      ∃ c, b.lo ≤ c ∧ floor ≤ c ∧ c ≤ b.hi ∧ b.width*c ≤ budget ∧
        Feasible bs (c+1) (budget-b.width*c)

def Greedy : List Block → Nat → Nat → Prop
  | [], _, _ => True
  | b :: bs, floor, budget =>
      let c := max b.lo floor
      c ≤ b.hi ∧ b.width*c ≤ budget ∧ Greedy bs (c+1) (budget-b.width*c)

private theorem relax (bs : List Block) {f g B C : Nat}
    (ok : Feasible bs f B) (hf : g ≤ f) (hb : B ≤ C) : Feasible bs g C := by
  induction bs generalizing f g B C with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨c, lo, prev, hi, cost, rest⟩ := ok
    exact ⟨c, lo, by omega, hi, by omega, ih rest (by omega) (by omega)⟩

/-- Choosing the least permitted count never rules out a feasible suffix. -/
theorem greedy_iff (bs : List Block) (floor budget : Nat) :
    Greedy bs floor budget ↔ Feasible bs floor budget := by
  induction bs generalizing floor budget with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    let m := max b.lo floor
    constructor
    · rintro ⟨hi, cost, rest⟩
      exact ⟨m, Nat.le_max_left _ _, Nat.le_max_right _ _, hi, cost, (ih _ _).mp rest⟩
    · rintro ⟨c, lo, prev, hi, cost, rest⟩
      have small : m ≤ c := Nat.max_le.mpr ⟨lo, prev⟩
      have cheap := Nat.mul_le_mul_left b.width small
      exact ⟨Nat.le_trans small hi, Nat.le_trans cheap cost,
        (ih _ _).mpr (relax bs rest (Nat.succ_le_succ small) (Nat.sub_le_sub_left cheap _))⟩

/-- Two tied labels, each reported as four hundredths. -/
theorem pair_iff (M h : Nat) :
    (1 ≤ M ∧ M ≤ 50 ∧ 2*h ≤ M ∧ rounded 100 M h = 4) ↔
    (h = 1 ∧ 23 ≤ M ∧ M ≤ 28) ∨ (h = 2 ∧ 45 ≤ M ∧ M ≤ 50) := by
  by_cases hm : 0 < M
  · rw [round_iff _ _ _ _ hm]
    by_cases one : h = 1
    · omega
    by_cases two : h = 2
    · omega
    by_cases zero : h = 0 <;> omega
  · omega

theorem quotient_iff (M h : Nat) :
    ((1 ≤ M ∧ M ≤ 50 ∧ 2*h ≤ M ∧ rounded 100 M h = 4) ∧ (1+h)^2 = 9) ↔
    h = 2 ∧ 45 ≤ M ∧ M ≤ 50 := by
  rw [pair_iff, show 9 = (3 : Nat)^2 by decide, Nat.pow_left_inj (by decide : 2 ≠ 0)]
  omega

end LatticeFiltration.RoundedRoots
