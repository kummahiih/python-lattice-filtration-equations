import Std

/-!
Gap bounds for subset supports, q = 5. Coordinates are unwrapped integers.
The lower bounds assume that w alternating pairs have been chosen and that
opposite words are separated by more than 2A. Fourier inversion and the
sign-change argument that give these hypotheses are outside this file.
The construction certifies the placement of sites only. The interpolation
weights and quantum recovery conditions are proved separately.
-/
namespace SubsetGaps

def V (x : Int) : Prop := x % 30 = 5 ∨ x % 30 = 25

/-- Two consecutive gaps, from V to U and from U to the next V. -/
def Step (A x u y : Int) : Prop :=
  V x ∧ u % 6 = 3 ∧ V y ∧ 2*A < u-x ∧ 2*A < y-u

/-- A chain of n steps, beginning and ending at V sites. -/
inductive Chain (A : Int) : Nat → Int → Int → Prop where
  | start (x : Int) : Chain A 0 x x
  | extend {n : Nat} {x y u z : Int} :
      Chain A n x y → Step A y u z → Chain A (n+1) x z

/-- Separation rules out any intermediate U in the short arc between
the two V sites at offsets -5 and +5 around a block boundary. -/
theorem short_arc (A t u : Int) (h : 1 ≤ A) :
    ¬ Step A (30*t-5) u (30*t+5) := by
  unfold Step V
  omega

theorem gaps (A x u y : Int) (h : 7 ≤ A) (s : Step A x u y) :
    16 ≤ u-x ∧ 16 ≤ y-u ∧ 32 ≤ y-x ∧
    (x % 30 = y % 30 → 60 ≤ y-x) ∧
    (x % 30 = 5 → y % 30 = 25 → 50 ≤ y-x) ∧
    (x % 30 = 25 → y % 30 = 5 → 40 ≤ y-x) ∧
    (10 ≤ A → x % 30 = 25 → y % 30 = 5 → 70 ≤ y-x) := by
  unfold Step V at s
  omega

/-- Each gap has a lower bound equal to a constant plus the change of a
potential. These changes telescope around the circle. -/
def potential (k x : Int) : Int := if x % 30 = 5 then 0 else k

theorem local_bounds (A x u y : Int) (s : Step A x u y) :
    (1 ≤ A → 30 + potential (-10) y - potential (-10) x ≤ y-x) ∧
    (7 ≤ A → 45 + potential 5 y - potential 5 x ≤ y-x) ∧
    (10 ≤ A → 60 + potential (-10) y - potential (-10) x ≤ y-x) := by
  unfold Step V at s
  unfold potential
  split <;> split <;> omega

theorem sum_bounds {A k c : Int} {n : Nat} {x y : Int}
    (bound : ∀ a b d : Int, Step A a b d →
        c + potential k d - potential k a ≤ d-a)
    (chain : Chain A n x y) :
    c * n + potential k y - potential k x ≤ y-x := by
  induction chain with
  | start => simp
  | extend _ edge ih =>
    have step := bound _ _ _ edge
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

/-- With w = 2B+1, the middle bound rounds 45w/30 up to 3B+2. -/
theorem cycle_bounds (A L x : Int) (B : Nat)
    (chain : Chain A (2*B+1) x (x+30*L)) :
    (1 ≤ A → 2*(B : Int)+1 ≤ L) ∧
    (7 ≤ A → 3*(B : Int)+2 ≤ L) ∧
    (10 ≤ A → 2*(2*(B : Int)+1) ≤ L) := by
  have same (k : Int) : potential k (x+30*L) = potential k x := by
    unfold potential
    rw [show (x+30*L) % 30 = x % 30 by omega]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := sum_bounds (k := -10) (c := 30)
      (fun a b d s => (local_bounds A a b d s).1 h) chain
    rw [same] at e
    omega
  · intro h
    have e := sum_bounds (k := 5) (c := 45)
      (fun a b d s => (local_bounds A a b d s).2.1 h) chain
    rw [same] at e
    omega
  · intro h
    have e := sum_bounds (k := -10) (c := 60)
      (fun a b d s => (local_bounds A a b d s).2.2 h) chain
    rw [same] at e
    omega

theorem middle_pair (x : Int) (hx : x % 30 = 5) :
    Step 9 x (x+22) (x+50) ∧ Step 9 (x+50) (x+70) (x+90) := by
  unfold Step V
  omega

theorem middle_close (x : Int) (hx : x % 30 = 5) :
    Step 9 x (x+28) (x+60) := by
  unfold Step V
  omega

theorem middle_prefix (B : Nat) :
    Chain 9 (2*B) 5 (5+90*(B : Int)) := by
  induction B with
  | zero => exact Chain.start 5
  | succ b ih =>
    have pair := middle_pair (5+90*(b : Int)) (by omega)
    rw [show 2*b.succ = 2*b+1+1 by omega,
        show 5+90*(b.succ : Int) = 5+90*(b : Int)+90 by omega]
    exact .extend (.extend ih pair.1) pair.2

theorem middle_placement (B : Nat) :
    Chain 9 (2*B+1) 5 (5+30*(3*(B : Int)+2)) := by
  rw [show 5+30*(3*(B : Int)+2) = 5+90*(B : Int)+60 by omega]
  exact .extend (middle_prefix B) (middle_close _ (by omega))

theorem first_placement (w : Nat) :
    Chain 6 w 5 (5+30*(w : Int)) := by
  induction w with
  | zero => exact .start 5
  | succ n ih =>
    apply Chain.extend (u := 21+30*(n : Int)) ih
    unfold Step V
    omega

/- At L = 2w, put the U word at 30t+3 and the V word at 30t+5.
The target index s is lifted to the integers before reducing modulo L.
These lemmas give the lags, signs and frequencies for the geometric sums. -/

theorem final_self (r t s h : Int) (lag : -28 ≤ h ∧ h ≤ 28) :
    30*t+r+h = 30*s+r ↔ h = 0 ∧ s = t := by
  omega

theorem final_cross (t s h : Int) (lag : -28 ≤ h ∧ h ≤ 28) :
    (30*t+3+h = 30*s+5 ↔ (h = 2 ∧ s = t) ∨ (h = -28 ∧ s = t-1)) ∧
    (30*t+5+h = 30*s+3 ↔ (h = -2 ∧ s = t) ∨ (h = 28 ∧ s = t+1)) := by
  omega

def phaseSign (t : Int) : Int := if t % 2 = 0 then 1 else -1

/-- A fixed carry multiplies the alternating sign by a constant even at wraparound. -/
theorem final_carry (w t k : Int) :
    phaseSign ((t+k) % (2*w)) = phaseSign t * phaseSign k := by
  unfold phaseSign
  rw [Int.emod_emod_of_dvd _ (show (2 : Int) ∣ 2*w from ⟨w, rfl⟩)]
  split <;> split <;> split <;> omega

/-- The modulation shifts d to a nonzero frequency modulo 2w.
The unmodulated frequency is also nonzero unless d is zero. -/
theorem final_frequencies (B w d : Int) (hw : w = 2*B+1)
    (tested : -2*B ≤ d ∧ d ≤ 2*B) :
    (w+d) % (2*w) ≠ 0 ∧ (d % (2*w) = 0 ↔ d = 0) := by
  rw [Int.emod_eq_of_lt (a := w+d) (b := 2*w) (by omega) (by omega)]
  refine ⟨by omega, ?_⟩
  by_cases hd : 0 ≤ d
  · rw [Int.emod_eq_of_lt hd (by omega)]
  · rw [← show (d+2*w) % (2*w) = d % (2*w) by simp,
        Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- A marked V-to-V step shorter than 50 in the middle range has only
one possible orientation and length. -/
theorem short_marked_step (A x u y : Int) (hA : 7 ≤ A)
    (s : Step A x u y) (short : y-x < 50) :
    x % 30 = 25 ∧ y % 30 = 5 ∧ y-x = 40 := by
  have g := gaps A x u y hA s
  unfold Step V at s
  omega

/-- A later start of the same type cannot occur before distance 60. -/
theorem marked_start_spacing (A x u y x' : Int) (hA : 7 ≤ A)
    (s : Step A x u y) (short : y-x < 50)
    (later : y ≤ x') (hx' : x' % 30 = 25) : 60 ≤ x'-x := by
  have g := short_marked_step A x u y hA s short
  omega

theorem no_consecutive_fifties (x y z : Int) (hx : V x) (hy : V y)
    (hz : V z) (first : y-x = 50) : z-y ≠ 50 := by
  unfold V at hx hy hz
  omega

theorem middle_ratio (B : Nat) (hB : 1 ≤ B) :
    3*(3*B+2) ≤ 5*(2*B+1) := by
  omega

end SubsetGaps
