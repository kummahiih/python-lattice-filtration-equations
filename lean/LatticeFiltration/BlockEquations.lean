import Std
import Init.Data.Rat.Lemmas

/-!
DSP V. The scalar coordinates of one tick are ordered. Matrix rows
are actual finite dot products over Rat. The strict-past convolution
uses only the first n input blocks, even at nonzero initial state.
-/
namespace LatticeFiltration.BlockEquations

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (n m : Nat) := Fin n → Vec m

variable {m n s : Nat}

def plus (x y : Vec n) : Vec n := fun i => x i + y i

def dot : {m : Nat} → Vec m → Vec m → Rat
  | 0, _, _ => 0
  | _+1, a, x => a 0 * x 0 + dot (fun i => a i.succ) (fun i => x i.succ)

def mv (a : Mat n m) (x : Vec m) : Vec n := fun i => dot (a i) x

theorem dot_plus (a x y : Vec m) : dot a (plus x y) = dot a x + dot a y := by
  induction m with
  | zero => simp [dot, Rat.zero_add]
  | succ m ih =>
    rw [dot, dot, dot, show (fun i : Fin m => plus x y i.succ) =
      plus (fun i => x i.succ) (fun i => y i.succ) from rfl, ih]
    simp only [plus, Rat.mul_add]
    grind

theorem mv_plus (a : Mat n m) (x y : Vec m) :
    mv a (plus x y) = plus (mv a x) (mv a y) := by
  funext i
  exact dot_plus (a i) x y

theorem mv_zero (a : Mat n m) : mv a (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold mv
  generalize a i = u
  clear a
  induction m with
  | zero => rfl
  | succ m ih => rw [dot, ih, Rat.mul_zero, Rat.zero_add]

def power (A : Mat n n) : Nat → Vec n → Vec n
  | 0, z => z
  | k+1, z => mv A (power A k z)

def state (A : Mat n n) (B : Mat n m) (z : Vec n) (x : Nat → Vec m) : Nat → Vec n
  | 0 => z
  | k+1 => plus (mv A (state A B z x k)) (mv B (x k))

def output (A : Mat n n) (B : Mat n m) (C : Mat s n) (D : Mat s m)
    (z : Vec n) (x : Nat → Vec m) (k : Nat) :=
  plus (mv C (state A B z x k)) (mv D (x k))

variable (A : Mat n n) (B : Mat n m) (C : Mat s n) (D : Mat s m)
         (z : Vec n) (x : Nat → Vec m)

theorem unique (u : Nat → Vec n) (start : u 0 = z)
    (step : ∀ i, u (i+1) = plus (mv A (u i)) (mv B (x i))) : u = state A B z x := by
  funext k
  induction k with
  | zero => exact start
  | succ k ih => rw [state, step, ih]

theorem restart (k : Nat) :
    (fun j => state A B z x (k+j)) = state A B (state A B z x k) (fun j => x (k+j)) := by
  apply unique
  · rfl
  · intro j
    rfl

theorem restart_output (k j : Nat) :
    output A B C D z x (k+j) =
      output A B C D (state A B z x k) (fun r => x (k+r)) j := by
  unfold output
  rw [← restart]

/-- At time k the newest strictly past input is multiplied by h 0.
The next input backwards is multiplied by h 1, and so on. -/
def past (h : Nat → Vec m → Vec n) (u : Nat → Vec m) : Nat → Vec n
  | 0 => fun _ => 0
  | k+1 => plus (past (fun j => h (j+1)) u k) (h 0 (u k))

theorem mv_past (h : Nat → Vec m → Vec n) (k : Nat) :
    mv C (past h x k) = past (fun j w => mv C (h j w)) x k := by
  induction k generalizing h with
  | zero => exact mv_zero C
  | succ k ih => rw [past, mv_plus, ih, past]

theorem state_formula (k : Nat) :
    state A B z x k = plus (power A k z) (past (fun j w => power A j (mv B w)) x k) := by
  induction k with
  | zero => funext i; simp [state, power, plus, past, Rat.add_zero]
  | succ k ih =>
    rw [state, ih, mv_plus, mv_past, past]
    funext i
    exact Rat.add_assoc _ _ _

/-- Autonomous response, strict block Toeplitz part and feedthrough. -/
theorem output_formula (k : Nat) :
    output A B C D z x k =
      plus (plus (mv C (power A k z))
        (past (fun j w => mv C (power A j (mv B w))) x k)) (mv D (x k)) := by
  rw [output, state_formula, mv_plus, mv_past]

end LatticeFiltration.BlockEquations
