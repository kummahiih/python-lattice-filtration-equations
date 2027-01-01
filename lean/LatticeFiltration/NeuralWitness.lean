import LatticeFiltration.NeuralBuckets

/-!
A rational four-channel witness for both outcomes of the guard.
The two weight vectors only differ by the sign on column 2 (zero-based).
Every marked price test is done after exponentiating and clearing denominators.
The extension to all sublattices uses the written Cauchy–Binet argument.
-/

namespace LatticeFiltration.NeuralWitness
open Std Lean.Grind NeuralRefit NeuralRefinement NeuralHierarchy NeuralGroupFlag NeuralBuckets

abbrev Label := Fin 4

def I : List Label := [0,1,2,3]
def N : List Nat := [0,1,2,3,4]

/-- Columns of a concrete calibration design, orthogonal after two column
subtractions. The paper uses labels 1,2,3,4 in place of Lean's 0,1,2,3. -/
def x (i : Label) (t : Nat) : Rat :=
  match i.val, t with
  | 0, 0 => 1
  | 1, 1 => 1
  | 1, 2 => -1
  | 1, 3 => 1
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 1 => 1
  | 3, 2 => -1
  | 3, 3 => 1
  | 3, 4 => 2
  | _, _ => 0

def w (plus : Bool) (_ : Unit) (i : Label) : Rat :=
  if i.val == 2 && !plus then -1 else 1

def L (plus : Bool) : List Label → Rat := groupCost N x [()] I id (w plus)

/-- The order and its generation use the actual refitting and sorting code. -/
def S (plus : Bool) : List Label := baseline N x [()] I id (w plus)
def F : List Label := [0,2,1,3]

theorem attained (plus : Bool) (A : List Label) (V : Unit → Label → Rat) :
    distortion N x [()] I (kept I id A) (w plus) (groupFit N x I id (w plus) A) =
      L plus A ∧ L plus A ≤ distortion N x [()] I (kept I id A) (w plus) V :=
  group_optimum N x [()] I id (w plus) (by decide) A V

def score (i : Label) : Rat :=
  match i.val with
  | 0 => 2/3
  | 1 => 12/7
  | 2 => 2
  | _ => 4

set_option maxHeartbeats 4000000 in
theorem singleton (plus : Bool) : (fun i => L plus [i]) = score := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases this with h|h|h|h <;> subst i <;> cases plus <;> decide +kernel

theorem scores (plus : Bool) :
    I.map (fun i => L plus [i]) = [2/3, 12/7, 2, 4] ∧ S plus = I := by
  change I.map (fun i => L plus [i]) = _ ∧ byValue (fun i => L plus [i]) = I
  rw [singleton]
  constructor
  · rfl
  · unfold byValue
    apply List.mergeSort_of_pairwise
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem pair (plus : Bool) :
    L plus (I.take 2) = 50/21 ∧ L plus (F.take 2) = (if plus then 6 else 2) := by
  cases plus <;> decide +kernel

def P (plus : Bool) := guardedPath N x [()] I id (w plus) (S plus) F

set_option maxHeartbeats 4000000 in
theorem result :
    P false 2 = [0,2] ∧ P true 2 = [0,1] ∧
    L false (F.take 2) < L false (I.take 2) ∧ L true (I.take 2) < L true (F.take 2) := by
  unfold P
  rw [(scores false).2, (scores true).2]
  decide +kernel

/-- All five budgets, with output sets written in baseline label order. -/
theorem paths (r : Nat) (hr : r ≤ 4) :
    P false r = path I F r ∧ P true r = I.take r := by
  by_cases two : r = 2
  · subst r
    exact ⟨result.1, result.2.1⟩
  have same : path I F r = I.take r := by
    have : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with e|e|e|e <;> subst r <;> decide +kernel
  unfold P
  rw [(scores false).2, (scores true).2]
  unfold guardedPath splice
  rw [same]
  simp

/-- The nonzero entries of the design Gram. -/
def H (i j : Label) : Int :=
  match i.val, j.val with
  | 0, 0 | 0, 2 | 2, 0 => 1
  | 1, 1 | 1, 3 | 3, 1 | 2, 2 => 3
  | 3, 3 => 7
  | _, _ => 0

theorem gram : (∀ i j : Label, dot N (x i) (x j) = (H i j : Rat)) ∧
    (∀ p : Bool, ∀ i : Label, w p () i * w p () i = 1) := by
  decide +kernel

/-- Write out both integer changes of generators. -/
def y (i : Label) (t : Nat) : Rat :=
  if i == 2 then x 2 t - x 0 t else if i == 3 then x 3 t - x 1 t else x i t

theorem orthogonal :
    (∀ t ∈ N, x 0 t = y 0 t ∧ x 1 t = y 1 t ∧ x 2 t = y 0 t + y 2 t ∧
      x 3 t = y 1 t + y 3 t) ∧
    (∀ i j : Label, dot N (y i) (y j) =
      if i = j then ([1,3,2,4] : List Rat)[i.val]'(i.isLt) else 0) := by
  decide +kernel

/-- Laplace expansion of the padded principal submatrix. Padding absent
coordinates by isolated diagonal ones keeps the determinant unchanged. -/
def padded (A : Mask 4) (i j : Label) : Int :=
  if A.bit i && A.bit j then H i j else if i = j then 1 else 0

def det3 (g : Label → Label → Int) (a b c : Label) :=
  g 1 a * (g 2 b * g 3 c - g 2 c * g 3 b) -
  g 1 b * (g 2 a * g 3 c - g 2 c * g 3 a) +
  g 1 c * (g 2 a * g 3 b - g 2 b * g 3 a)

def minor (A : Mask 4) :=
  let g := padded A
  g 0 0 * det3 g 1 2 3 - g 0 1 * det3 g 0 2 3 +
  g 0 2 * det3 g 0 1 3 - g 0 3 * det3 g 0 1 2

def stage (r : Nat) : Mask 4 := ⟨fun i => decide (i ∈ F.take r)⟩

theorem ordinates : (List.range 5).map (fun r => minor (stage r)) = [1,1,2,6,24] := by
  decide +kernel

/-- Cross-multiplied comparison at exp(2λ) = (2r+1)/2.
This stays in integer arithmetic even though λ itself is usually irrational. -/
def wins (r : Nat) (A : Mask 4) : Prop :=
  minor (stage r) * 2^r * (2*(r : Int)+1)^size A <
    minor A * 2^size A * (2*(r : Int)+1)^r

instance (r : Nat) (A : Mask 4) : Decidable (wins r A) := by
  unfold wins
  infer_instance

set_option maxHeartbeats 6000000 in
theorem exposed (r : Nat) (hr : r ≤ 4) (A : Mask 4) (hne : A ≠ stage r) :
    size (stage r) = r ∧ 0 < minor A ∧ wins r A := by
  have check : ∀ k : Fin 5, size (stage k.val) = k.val ∧
      ∀ B ∈ masks 4, 0 < minor B ∧
        ((∀ i : Label, B.bit i = (stage k.val).bit i) ∨ wins k.val B) := by
    decide +kernel
  obtain ⟨len, h⟩ := check ⟨r, by omega⟩
  obtain ⟨pos, same | less⟩ := h A (complete A)
  · exfalso
    apply hne
    exact congrArg Mask.mk (funext same)
  · exact ⟨len, pos, less⟩

def stages := [stage 4, stage 3, stage 2, stage 1, stage 0]

theorem refined : order stages = F := by
  apply List.Perm.eq_of_pairwise _ (sorted (misses stages))
  · unfold before
    decide +kernel
  · exact (perm (misses stages)).trans ((List.Perm.swap 2 1 [3]).cons 0)
  · intro a b _ _
    unfold before
    grind

/-- Product of the selected squared lengths of the orthogonal basis. -/
def weight (A : Mask 4) : Int :=
  ((I.filter A.bit).map fun i => ([1,3,2,4] : List Int)[i.val]'(i.isLt)).prod

private theorem floor_weight (A : Mask 4) : 0 < weight A ∧ minor (stage (size A)) ≤ weight A := by
  have check : ∀ B ∈ masks 4, 0 < weight B ∧ minor (stage (size B)) ≤ weight B := by
    decide +kernel
  exact check A (complete A)

private theorem sum_bound {α : Type} (f : α → Int) (pos : ∀ i, 0 ≤ f i) (l : List α) :
    0 ≤ (l.map f).sum ∧ ∀ i ∈ l, f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := pos i
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, fun j hj => by have := ih.2 j hj; omega⟩

/-- For any nonzero integral vector of rank-r minors, its weighted sum of
squares is at least the squared volume of the displayed rank-r prefix.
Applying this to a sublattice uses Cauchy–Binet in the paper. -/
theorem exterior_bound (r : Nat) (z : Mask 4 → Int)
    (nz : ∃ A, size A = r ∧ z A ≠ 0) :
    minor (stage r) ≤ (((masks 4).filter fun A => size A == r).map
      (fun A => weight A * (z A)^2)).sum := by
  obtain ⟨A, rfl, nonzero⟩ := nz
  have pos : ∀ B, 0 ≤ weight B * (z B)^2 := fun B =>
    Int.mul_nonneg (Int.le_of_lt (floor_weight B).1) OrderedRing.sq_nonneg
  apply le_trans _ ((sum_bound _ pos _).2 A (List.mem_filter.mpr ⟨complete A, by simp⟩))
  apply le_trans (floor_weight A).2
  have h : 1 ≤ (z A)^2 := by
    have hp : (0 : Int) ≤ (z A)^2 := OrderedRing.sq_nonneg
    have hz : (z A)^2 ≠ 0 := by
      rw [Int.pow_succ, Int.pow_one]
      exact Int.mul_ne_zero nonzero nonzero
    omega
  simpa only [Int.mul_one] using
    Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (floor_weight A).1)

end LatticeFiltration.NeuralWitness
