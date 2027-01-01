import LatticeFiltration.NeuralAlgorithm

/-!
CCXXVIII. Cost of enumerating the marked coordinate sections, taking
their lower hull and evaluating two complete refitted loss paths.

The units are scalar operations and slope comparisons. Schur updates
use full dense arrays. Cholesky touches one triangle and charges one
operation per square root. Array allocation, integer bit costs, Gram
formation, sorting, validation and final regression solves
are outside these kernels. The enumeration is a list of masks for
counting. A traversal does not have to store this list.
-/

namespace LatticeFiltration.NeuralCost

abbrev Mask := List Bool

/-- A true entry means a pivot was chosen. The root chooses none.
Below the root, increase the chosen indices strictly. First come
all nodes choosing the first index, then the nonroot nodes omitting
it. This is the order of the recursive principal-minor traversal. -/
def children : Nat → List Mask
  | 0 => []
  | n+1 =>
    (List.replicate n false :: children n).map (true :: ·) ++
      (children n).map (false :: ·)

def visits (n : Nat) : List Mask := List.replicate n false :: children n

private theorem split_visits (n : Nat) :
    (visits (n+1)).Perm
      ((visits n).map (true :: ·) ++ (visits n).map (false :: ·)) := by
  simp only [visits, children, List.replicate_succ, List.map_cons]
  exact List.perm_middle.symm

/-- The traversal visits each mask of the right size exactly once. -/
theorem coverage (n : Nat) :
    (visits n).Nodup ∧ ∀ m : Mask, m ∈ visits n ↔ m.length = n := by
  induction n with
  | zero => simp [visits, children]
  | succ n ih =>
    rw [(split_visits n).nodup_iff]
    constructor
    · rw [List.nodup_append]
      have h := ih.1
      unfold List.Nodup at h
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using h
      · simpa [List.Nodup, List.pairwise_map] using h
      · intro a ha b hb
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        simp
    · intro m
      rw [(split_visits n).mem_iff]
      cases m with
      | nil => simp
      | cons a m => cases a <;> simp [ih.2]

theorem visit_count (n : Nat) : (visits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(split_visits n).length_eq]
    simp only [List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Select true for retained labels and false for the remaining labels.
The latter include indices skipped by the pivot order. -/
def width (bit : Bool) : Mask → Nat
  | [] => 0
  | x :: xs => if x = bit then width bit xs + 1 else width bit xs

private theorem sum_perm {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def total (n : Nat) (bit : Bool) (f : Nat → Nat) :=
  ((visits n).map (fun m => f (width bit m))).sum

private theorem recurrence (n : Nat) (bit : Bool) (f : Nat → Nat) :
    total (n+1) bit f = total n bit f + total n bit (fun r => f (r+1)) := by
  unfold total
  rw [sum_perm ((split_visits n).map (fun m => f (width bit m))),
    List.map_append, List.sum_append, List.map_map, List.map_map]
  cases bit
  · rfl
  · rw [Nat.add_comm]; rfl

private theorem linear (n s : Nat) (bit : Bool) :
    2 * total n bit (fun r => s+r) = (2*s+n)*2^n := by
  induction n generalizing s with
  | zero => simp [total, visits, children, width]
  | succ n ih =>
    have eq : (fun r => s+(r+1)) = (fun r => s+1+r) := by funext r; omega
    rw [recurrence, Nat.mul_add, eq, ih, ih, Nat.pow_succ]
    grind

theorem scans (n : Nat) (bit : Bool) : 2 * total n bit (fun i => i) = n * 2^n := by
  simpa using linear n 0 bit

private theorem quadratic (n s : Nat) (bit : Bool) :
    4 * total n bit (fun r => (s+r)^2) = ((2*s+n)^2+n)*2^n := by
  induction n generalizing s with
  | zero => simp [total, visits, children, width]; grind
  | succ n ih =>
    have eq : (fun r => (s+(r+1))^2) = (fun r => (s+1+r)^2) := by
      funext r
      rw [show s + (r+1) = s+1+r by omega]
    rw [recurrence, Nat.mul_add, eq, ih, ih, Nat.pow_succ]
    grind

/-- Sum of square dimensions. With bit false this counts the optional
loss table's multiply-accumulates, including the root. -/
theorem squares (n : Nat) (bit : Bool) : 4 * total n bit (·^2) = n*(n+1)*2^n := by
  simpa [Nat.pow_two, Nat.mul_add] using quadratic n 0 bit

/-- Each child computes the full square Schur array on entry.
The root already has its array. -/
def updates (n : Nat) := ((children n).map (fun m => (width false m)^2)).sum

private theorem root_width (n : Nat) : width false (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, width, ih]

theorem update_count (n : Nat) : 4 * (n^2 + updates n) = n*(n+1)*2^n := by
  simpa [total, visits, updates, root_width] using squares n false

private theorem cubic (n s : Nat) (bit : Bool) :
    8 * total n bit (fun r => (s+r)^3) = ((2*s+n)^3 + 3*n*(2*s+n))*2^n := by
  induction n generalizing s with
  | zero => simp [total, visits, children, width]; grind
  | succ n ih =>
    have eq : (fun r => (s+(r+1))^3) = (fun r => (s+1+r)^3) := by
      funext r
      rw [show s + (r+1) = s+1+r by omega]
    rw [recurrence, Nat.mul_add, eq, ih, ih, Nat.pow_succ]
    grind

theorem cubes (n : Nat) (bit : Bool) : 8 * total n bit (·^3) = n^2*(n+3)*2^n := by
  have h := cubic n 0 bit
  simp only [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  grind

private theorem scale_sum (l : List Mask) (f : Mask → Nat) (c : Nat) :
    (l.map (fun x => c*f x)).sum = c*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- First three moments of the principal submatrix dimension.
Each selected group comprises b scalar coordinates. -/
theorem grouped (n b : Nat) :
    2 * total n true (fun r => b*r) = b*n*2^n ∧
    4 * total n true (fun r => (b*r)^2) = b^2*n*(n+1)*2^n ∧
    8 * total n true (fun r => (b*r)^3) = b^3*n^2*(n+3)*2^n := by
  have scaled (p : Nat) : total n true (fun r => (b*r)^p) = b^p*total n true (·^p) := by
    unfold total
    simp only [Nat.mul_pow]
    exact scale_sum _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have one := scaled 1
    simp only [Nat.pow_one] at one
    rw [one, Nat.mul_left_comm, scans]
    grind
  · rw [scaled, Nat.mul_left_comm, squares]
    grind
  · rw [scaled, Nat.mul_left_comm, cubes]
    grind

/-- Right-looking dense Cholesky, updating only the lower triangle.
At order r+1 charge one square root, r divisions, and two operations
per lower-triangular entry (r entries down to one). Log determinant
evaluation after factorization is excluded. -/
def cholesky : Nat → Nat
  | 0 => 0
  | r+1 => 1 + r + r*(r+1) + cholesky r

theorem cholesky_count (p : Nat) :
    6 * cholesky p = p*(p+1)*(2*p+1) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [cholesky, Nat.mul_add, ih]; grind

private theorem total_eq (n : Nat) (f g : Nat → Nat) (h : ∀ i, f i = g i) :
    total n true f = total n true g := by rw [funext h]

private theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n true (fun r => f r + g r) = total n true f + total n true g := by
  unfold total
  generalize visits n = l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem total_scale (n c : Nat) (f : Nat → Nat) :
    total n true (fun r => c*f r) = c*total n true f := scale_sum _ _ _

/-- Fresh factorizations for all subsets of n groups of size b.
The left side clears all denominators, including for n = 0 or 1. -/
theorem grouped_cholesky (n b : Nat) :
    24 * total n true (fun r => cholesky (b*r)) =
      (b^3*n^2*(n+3) + 3*b^2*n*(n+1) + 2*b*n)*2^n := by
  obtain ⟨l,s,c⟩ := grouped n b
  have h := total_eq n (fun r => 6 * cholesky (b*r))
      (fun r => 2 * (b*r)^3 + 3*(b*r)^2 + b*r) (by intro i; rw [cholesky_count]; grind)
  rw [total_scale, total_add, total_add, total_scale, total_scale] at h
  rw [show 24 = 4*6 from rfl, Nat.mul_assoc, h]
  grind

/-- The arithmetic model for sixteen groups of sixteen, evaluated via
the closed form. This avoids kernel reduction of a 65,536-mask list. -/
theorem cholesky_sixteen :
    total 16 true (fun r => cholesky (16*r)) = 54974742528 := by
  have h := grouped_cholesky 16 16
  have eq : ((16:Nat)^3*16^2*(16+3) + 3*16^2*16*(16+1) + 2*16*16)*2^16 =
      24*54974742528 := by decide
  rw [eq] at h
  omega

/-- Uniform two-sided bounds in the number of groups and group size. -/
theorem cholesky_bounds (n b : Nat) :
    let T := total n true (fun r => cholesky (b*r))
    (n*b)^3*2^n ≤ 24*T ∧ 2*T ≤ (n*b)^3*2^n := by
  intro T
  have h := grouped_cholesky n b
  change 24*T = _ at h
  have lower : (n*b)^3 ≤ b^3*n^2*(n+3) + 3*b^2*n*(n+1) + 2*b*n := by
    grind
  have upper : b^3*n^2*(n+3) + 3*b^2*n*(n+1) + 2*b*n ≤ 12*(n*b)^3 := by
    cases n <;> cases b <;> grind
  rw [h]
  have hi := Nat.mul_le_mul_right (2^n) upper
  rw [← h, Nat.mul_assoc 12] at hi
  exact ⟨Nat.mul_le_mul_right _ lower, by omega⟩

/-- Scalar arithmetic in the principal-minor traversal.
Each nonroot node charges three field operations per Schur update
and two multiplications for the squared-volume recurrence. Another
n divisions recover the scores. The optional loss table charges
one product and one addition per entry, starting at zero. -/
def profile (n : Nat) (benchmark : Bool) : Nat :=
  3 * updates n + 2 * (children n).length + n +
    (if benchmark then 2 * total n false (·^2) else 0)

theorem profile_count (n : Nat) (benchmark : Bool) :
    4 * profile n benchmark + 12*n^2 + 8 =
      ((if benchmark then 5 else 3) * n*(n+1) + 8)*2^n + 4*n := by
  have nodes := visit_count n
  rw [visits, List.length_cons] at nodes
  have squares' := squares n false
  have cells := update_count n
  cases benchmark <;> simp only [profile, Bool.false_eq_true, ite_true, ite_false] <;> grind

/-- Explicit two-sided cell bound, in particular Θ(n² 2ⁿ). -/
theorem update_bounds (n : Nat) (hn : 3 ≤ n) :
    n^2*2^n ≤ 8*updates n ∧ 2*updates n ≤ n^2*2^n := by
  have pow : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have lo := Nat.mul_le_mul_left (n^2) pow
  have hi := Nat.mul_le_mul_right (2^n) (Nat.le_mul_of_pos_left n (by omega : 0 < n))
  have eq := update_count n
  grind

/-- Total cell count for components of width at most b. -/
theorem bounded_width (sizes : List Nat) (b : Nat) (h : ∀ n ∈ sizes, n ≤ b) :
    4 * (sizes.map updates).sum ≤ sizes.sum * (b+1) * 2^b := by
  induction sizes with
  | nil => simp
  | cons n ns ih =>
    have hn := h n List.mem_cons_self
    have tail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have top := Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.succ_le_succ hn))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have eq := update_count n
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Reverse path on a d-wide scalar layer. At residual width r+1
contract the full square array with a precomputed weight Gram.
The Schur step then computes a new square array of width r. -/
def path : Nat → Nat
  | 0 => 0
  | r+1 => 2*(r+1)^2 + 3*r^2 + path r

theorem path_count (d : Nat) : 6*path d + 3*d^2 = 10*d^3 + 5*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [path]; grind

theorem path_bounds (d : Nat) : d^3 ≤ path d ∧ path d ≤ 2*d^3 := by
  have eq := path_count d
  cases d with
  | zero => decide
  | succ d => grind

/-- Cost proxies when separate dense systems are solved at every rank,
from keeping zero groups through keeping all n. The triangular count
also counts candidate evaluations in greedy group elimination, before
any cache hits. -/
theorem rank_sums (n b : Nat) :
    2 * (List.range (n+1)).sum = n*(n+1) ∧
    6 * ((List.range (n+1)).map (fun r => (b*r)^2)).sum = b^2*n*(n+1)*(2*n+1) ∧
    4 * ((List.range (n+1)).map (fun r => (b*r)^3)).sum = b^3*n^2*(n+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ (n := n+1)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_add]
    grind

/-- Alternative grouped sweep. Eliminate one scalar coordinate at a
time, contracting only at group boundaries. This does not count
repeated solves. -/
def groupedPath (n b : Nat) :=
  3 * ((List.range (n*b)).map (·^2)).sum +
  2 * ((List.range (n+1)).map (fun r => (b*r)^2)).sum

theorem grouped_path_count (n b : Nat) :
    let d := n*b
    6 * groupedPath n b + 9*d^2 =
      6*d^3 + 3*d + 2*b^2*n*(n+1)*(2*n+1) := by
  intro d
  have aux (i : Nat) : 6 * ((List.range i).map (·^2)).sum + 3*i^2 = 2*i^3+i := by
    cases i with
    | zero => rfl
    | succ i =>
      have h := (rank_sums i 1).2.1
      simp only [Nat.one_mul, Nat.one_pow] at h
      grind
  have hi := aux (n*b)
  have hn := (rank_sums n b).2.1
  unfold groupedPath
  grind

/-- All strict chords through a fixed rank r have a left endpoint
among the r lower ranks and a right endpoint among the n-r higher
ones. The two boundary ranks contribute zero. -/
def chordTests (n : Nat) := ((List.range (n+1)).map (fun r => r*(n-r))).sum

private theorem next_chords (n : Nat) (l : List Nat) (h : ∀ i ∈ l, i ≤ n) :
    (l.map (fun r => r*(n+1-r))).sum =
      (l.map (fun r => r*(n-r))).sum + l.sum := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    have step : n + 1 - r = n - r + 1 := by have := h r List.mem_cons_self; omega
    have tail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.sum_cons, tail, step, Nat.mul_add, Nat.mul_one]
    omega

/-- Cost of the optional all-chords diagnostic, separate from the
linear stack pass. -/
theorem chord_count (n : Nat) : 6 * chordTests n + n = n^3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : chordTests (n+1) = chordTests n + (List.range (n+1)).sum := by
      unfold chordTests
      rw [List.range_succ (n := n+1), List.map_append, List.sum_append,
        next_chords n _ (by intro i hi; exact Nat.le_of_lt_succ (List.mem_range.mp hi))]
      simp
    rw [step]
    have := (rank_sums n 1).1
    grind

section Stack

open Lean.Grind Std LatticeFiltration.NeuralAlgorithm

variable {R : Type} [Field R] [LT R] [DecidableLT R]

/-- Count exactly the slope comparisons used in one stack insertion. -/
def pushTests (z : Point R) : List (Point R) → Nat
  | y :: x :: xs =>
    if slope y x < slope z y then 1 else 1 + pushTests z (x :: xs)
  | _ => 0

def hullTests : List (Point R) → Nat
  | [] => 0
  | z :: l => pushTests z (hull l) + hullTests l

private theorem push_budget (z : Point R) (l : List (Point R)) :
    pushTests z l + (push z l).length ≤ l.length + 2 ∧
    1 ≤ (push z l).length ∧ (1 ≤ l.length → 2 ≤ (push z l).length) := by
  induction l with
  | nil => simp [pushTests, push]
  | cons y ys ih =>
    cases ys with
    | nil => simp [pushTests, push]
    | cons x xs =>
      rw [pushTests, push]
      simp only [List.length_cons] at ih ⊢
      split
      · simp; omega
      · omega

/-- Amortized stack argument for the verified lower hull. Every
insertion costs at most two with stack length as potential. The
first two insertions have no comparisons. -/
theorem hull_budget (l : List (Point R)) (h : 2 ≤ l.length) :
    hullTests l + (hull l).length + 2 ≤ 2 * l.length ∧ 2 ≤ (hull l).length := by
  induction l with
  | nil => simp at h
  | cons z zs ih =>
    by_cases next : 2 ≤ zs.length
    · obtain ⟨prior, size⟩ := ih next
      obtain ⟨budget, _, enough⟩ := push_budget z (hull zs)
      rw [hull, hullTests, List.length_cons]
      omega
    · match zs with
      | [] => simp at h
      | [_] => simp [hullTests, hull, pushTests, push]
      | _ :: _ :: _ => simp at next

/-- For n+1 rank representatives, at most max(0, 2n−2) slope comparisons. -/
theorem hull_bound (l : List (Point R)) {n : Nat} (size : l.length = n + 1) :
    hullTests l ≤ 2*n-2 := by
  by_cases large : 2 ≤ l.length
  · have := hull_budget l large
    omega
  · match l with
    | [] => simp [hullTests]
    | [_] => simp [hullTests, hull, pushTests]
    | _ :: _ :: _ => simp at large

end Stack

end LatticeFiltration.NeuralCost
