import LatticeFiltration.NeuralBuckets
import LatticeFiltration.NeuralCost

/-!
Cost model for the exhaustive grouped scan. Transport the principal-minor
counts to the finite masks of the executable selector, count its rank
comparisons, and apply the stack potential to the points actually fed
to the hull. The numerical kernels describe one full-rank dense schedule
with cached scores. `scan_count` starts with supplied Grams. `full_bounds`
includes Gram formation, sorting, the guard and each requested fit.
The unit is one scalar operation or comparison. Timings, bit complexity
and the cost of reducing the Lean specification remain outside the model.
-/

namespace LatticeFiltration.NeuralScan
open Std Lean.Grind NeuralGroupFlag NeuralBuckets NeuralRefinement
open NeuralCost (width visits total cholesky groupedPath hullTests)

variable {n : Nat}

/-- Read off the bits in label order. -/
def bits (A : Mask n) := (List.finRange n).map A.bit

private theorem extended (a : Bool) (A : Mask n) :
    bits (extend a A) = a :: bits A := by
  simp [bits, List.finRange_succ, extend, Function.comp_def]

theorem width_size (A : Mask n) : width true (bits A) = size A := by
  unfold bits size
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => cases h : A.bit i <;> simp [width, h, ih]

/-- Mask enumeration and the pivot traversal differ only in order. -/
theorem mask_traversal (n : Nat) : ((masks n).map bits).Perm (visits n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    have step : (visits (n+1)).Perm
        ((visits n).map (true :: ·) ++ (visits n).map (false :: ·)) := by
      simp only [visits, NeuralCost.children, List.replicate_succ, List.map_cons]
      exact List.perm_middle.symm
    rw [masks, List.map_append]
    simp only [List.map_map, Function.comp_def, extended]
    apply List.Perm.trans List.perm_append_comm
    apply List.Perm.trans _ step.symm
    have e := (ih.map (true :: ·)).append (ih.map (false :: ·))
    simpa only [List.map_map, Function.comp_def] using e

private theorem sum_perm {l r : List Nat} (perm : l.Perm r) : l.sum = r.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

private theorem realize {r : Nat} (h : r ≤ n) : ∃ A : Mask n, size A = r := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    exact ⟨⟨fun _ => false⟩, this.symm⟩
  | succ n ih =>
    cases r with
    | zero =>
      obtain ⟨A, e⟩ := ih (Nat.zero_le n)
      exact ⟨extend false A, by rw [← width_size, extended, width, width_size, e]; rfl⟩
    | succ r =>
      obtain ⟨A, e⟩ := ih (Nat.le_of_succ_le_succ h)
      exact ⟨extend true A, by rw [← width_size, extended, width, width_size, e]; rfl⟩

variable {R : Type} [Field R] [LT R] [DecidableLT R] [DecidableEq R]

/-- Every size-dependent charge transfers to the very buckets used by
`NeuralBuckets.run`, independently of the order of visiting masks. -/
theorem bucket_total (n : Nat) (w : R) (f : Nat → Nat) :
    ((entries (buckets n w)).map (fun A => f (size A))).sum = total n true f := by
  have p := ((bins_perm (Mask.rank w) (masks n)).map bits).trans (mask_traversal n)
  have e := sum_perm (p.map (fun m => f (width true m)))
  simpa only [List.map_map, Function.comp_def, width_size, buckets, total] using e

private def weight (w : R) : Nat → R
  | 0 => 0
  | r+1 => w + weight w r

omit [LT R] [DecidableLT R] [DecidableEq R] in
private theorem rank_size (w : R) (A : Mask n) :
    Mask.rank w A = weight w (size A) := by
  unfold Mask.rank size
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : A.bit i <;> simp [Mask.count, h, ih, weight] <;> grind

variable [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {w : R}

omit [DecidableLT R] [DecidableEq R] in
private theorem weight_inj (hw : 0 < w) {i j : Nat} (eq : weight w i = weight w j) :
    i = j := by
  have nn (k : Nat) : 0 ≤ weight w k := by
    induction k <;> rw [weight] <;> grind
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => have := nn j; rw [weight, weight] at eq; grind
  | succ i ih =>
    cases j with
    | zero => have := nn i; rw [weight, weight] at eq; grind
    | succ j =>
      rw [weight, weight] at eq
      exact congrArg Nat.succ (ih (by grind))

/-- Each rank from zero to n occurs exactly once as a bucket label. -/
theorem rank_table (n : Nat) (hw : 0 < w) :
    ((buckets n w).map (fun t => size t.1)).Perm (List.range (n+1)) := by
  obtain ⟨_, _, cover, uniform, desc⟩ := buckets_spec n w
  have nd : ((buckets n w).map (fun t => size t.1)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ desc
    intro a b lt eq
    change size a.1 = size b.1 at eq
    rw [rank_size, rank_size, eq] at lt
    exact lt_irrefl lt
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro r
  rw [List.mem_range, List.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    have := List.length_filter_le t.1.bit (List.finRange n)
    rw [List.length_finRange] at this
    exact Nat.lt_succ_of_le this
  · intro h
    obtain ⟨A, e⟩ := realize (Nat.le_of_lt_succ h)
    obtain ⟨t, mem, hit⟩ := cover A
    have eq := uniform t mem A hit
    rw [rank_size, rank_size, e] at eq
    exact ⟨t, mem, weight_inj hw eq.symm⟩

theorem row_count (n : Nat) (hw : 0 < w) : (buckets n w).length = n+1 := by
  simpa using (rank_table n hw).length_eq

/-- Instrument `pick` with one strict comparison per challenger. Values
of C are assumed available from the one evaluation per mask. -/
def timedPick {α : Type} (C : α → R) (a : α) : List α → α × Nat
  | [] => (a, 0)
  | x :: xs =>
    let out := timedPick C (if C x < C a then x else a) xs
    (out.1, out.2 + 1)

omit [Field R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq R] in
theorem timed_pick {α : Type} (C : α → R) (a : α) (xs : List α) :
    timedPick C a xs = (pick C a xs, xs.length) := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => rw [timedPick, ih, pick, List.length_cons]

def pickTests {α : Type} (C : α → R) (rows : Rows α) : Nat :=
  (rows.map (fun t => (timedPick C t.1 t.2).2)).sum

omit [Field R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq R] in
private theorem tests_entries {α : Type} (C : α → R) (rows : Rows α) :
    pickTests C rows + rows.length = (entries rows).length := by
  unfold pickTests entries
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, timed_pick, List.length_cons,
      List.flatMap_cons, List.length_append] at ih ⊢
    omega

/-- The nonempty-bucket implementation omits n+1 initial comparisons
against infinity. The points are exactly those used by `compute`. -/
theorem point_counts (hw : 0 < w) (C : Mask n → R) :
    let rows := buckets n w
    let reps := rows.map fun t => pick C t.1 t.2
    let pts := reps.map (point (Mask.domain n w hw) C)
    pickTests C rows + (n+1) = 2^n ∧
      pts.length = n+1 ∧ hullTests pts ≤ 2*n-2 := by
  intro rows reps pts
  have e : rows.length = n+1 := row_count n hw
  have p : pts.length = n+1 := by simp only [pts, reps, List.length_map, e]
  have tests := tests_entries C rows
  rw [e] at tests
  exact ⟨tests.trans (buckets_spec n w).2.1, p, NeuralCost.hull_bound pts p⟩

/-- Solve one triangular system on one dense right hand side. Row j+1
uses j products, j subtractions and one division. -/
def triangular : Nat → Nat
  | 0 => 0
  | j+1 => 2*j + 1 + triangular j

theorem triangular_count (p : Nat) : triangular p = p^2 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [triangular, ih]; grind

/-- Form the entire inverse by Cholesky and two dense solves per column,
without exploiting identity right hand sides. -/
def inverseCost (p : Nat) := cholesky p + 2*p*triangular p

/-- Compute H⁻¹ once and invert each of its diagonal blocks. Charge
a product and an addition per contraction cell against a supplied weight
Gram. This schedule requires positive definite H. -/
def scores (n b : Nat) :=
  inverseCost (n*b) + n*(inverseCost b + 2*b^2)

theorem score_count (n b : Nat) :
    let d := n*b
    scores n b = cholesky d + 2*d^3 + n*(cholesky b + 2*b^3 + 2*b^2) := by
  intro d
  simp only [scores, inverseCost, triangular_count, d]
  grind

/-- One factorization per selected Gram, excluding submatrix extraction
and mask manipulations. -/
def factorWork (n b : Nat) (w : R) :=
  ((entries (buckets n w)).map (fun A => cholesky (b * size A))).sum

/-- Diagonal entries processed. Each costs one logarithm and one
addition into a zero-initialized sum. -/
def diagonalWork (n b : Nat) (w : R) :=
  ((entries (buckets n w)).map (fun A => b * size A)).sum

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem kernel_counts (n b : Nat) (w : R) :
    24 * factorWork n b w =
      (b^3*n^2*(n+3) + 3*b^2*n*(n+1) + 2*b*n)*2^n ∧
    2 * diagonalWork n b w = b*n*2^n := by
  unfold factorWork diagonalWork
  rw [bucket_total n w (fun r => cholesky (b*r)), bucket_total n w (fun r => b*r)]
  exact ⟨NeuralCost.grouped_cholesky n b, (NeuralCost.grouped n b).1⟩

/-- Charge the first comparison with infinity in each bucket, as in a
streaming implementation. One slope comparison is a single test. -/
def comparisons (hw : 0 < w) (C : Mask n → R) :=
  let rows := buckets n w
  let reps := rows.map fun t => pick C t.1 t.2
  pickTests C rows + rows.length + hullTests (reps.map (point (Mask.domain n w hw) C))

/-- After H, G and the weight Gram are supplied, combine the section
kernel, rank comparisons, hull tests, singleton scores and two loss
sweeps. Sorting, guard logic, slope arithmetic, data movement, and
forming the exported fits lie outside this sum. -/
def scanWork (b : Nat) (hw : 0 < w) (C : Mask n → R) :=
  factorWork n b w + 2 * diagonalWork n b w + comparisons hw C +
    scores n b + 2 * groupedPath n b

/-- Exact cost with the sole cost-dependent term h isolated. The
full-rank numerical schedule charges every Schur pivot. -/
theorem scan_count (b : Nat) (hw : 0 < w) (C : Mask n → R) :
    let d := n*b
    let reps := (buckets n w).map fun t => pick C t.1 t.2
    let h := hullTests (reps.map (point (Mask.domain n w hw) C))
    let T := total n true (fun r => cholesky (b*r))
    let S := cholesky d + 2*d^3 + n*(cholesky b + 2*b^3 + 2*b^2)
    h ≤ 2*n-2 ∧ scanWork b hw C = T + (d+1)*2^n + h + S + 2*groupedPath n b := by
  intro d reps h T S
  obtain ⟨pickCount, _, bound⟩ := point_counts hw C
  have cmp : comparisons hw C = 2^n+h := by
    unfold comparisons
    dsimp only
    rw [row_count n hw, pickCount]
  have facts : factorWork n b w = T := bucket_total n w (fun r => cholesky (b*r))
  have diag := (kernel_counts n b w).2
  have sc : scores n b = S := score_count n b
  refine ⟨bound, ?_⟩
  rw [scanWork, facts, diag, cmp, sc, Nat.mul_comm b n, Nat.add_mul, Nat.one_mul]
  unfold d
  omega

private theorem chol_le (p : Nat) : cholesky p ≤ p^3 := by
  have h := NeuralCost.cholesky_count p
  cases p <;> grind

theorem scores_le (n b : Nat) : scores n b ≤ 8*(n*b)^3 := by
  have db := chol_le (n*b)
  have blk := chol_le b
  have h : cholesky b + 2*b^3 + 2*b^2 ≤ 5*b^3 := by cases b <;> grind
  have scale := Nat.mul_le_mul_left n h
  have grow : n*(5*b^3) ≤ 5*(n*b)^3 := by cases n <;> grind
  rw [score_count]
  omega

theorem sweep_le (n b : Nat) : groupedPath n b ≤ 2*(n*b)^3 := by
  have e := NeuralCost.grouped_path_count n b
  dsimp only at e
  cases n <;> cases b <;> grind

/-- Uniform two-sided bounds for the combined count on nonempty
layers with positive integral group width. -/
theorem scan_bounds (b : Nat) (hw : 0 < w) (C : Mask n → R) (hn : 0 < n) (hb : 0 < b) :
    let D := (n*b)^3 * 2^n
    D ≤ 24 * scanWork b hw C ∧ scanWork b hw C ≤ 9 * D := by
  intro D
  obtain ⟨tests, cost⟩ := scan_count b hw C
  have score := score_count n b
  dsimp only at score
  rw [← score] at cost
  obtain ⟨lo, hi⟩ := NeuralCost.cholesky_bounds n b
  have s := scores_le n b
  have p := sweep_le n b
  have test_le : 2*n-2 ≤ (n*b)^3 := by
    have e : 2*n ≤ (n*b)^3 + 2 := by cases n <;> cases b <;> grind
    omega
  have scale : n*b + 1 ≤ 2*(n*b)^3 := by cases n <;> cases b <;> grind
  have linear := Nat.mul_le_mul_right (2^n) scale
  rw [Nat.mul_assoc 2] at linear
  have pow : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have double := Nat.mul_le_mul_left ((n*b)^3) pow
  unfold D
  omega

section Insertion

/-- An insertion schedule for cached singleton scores. Each comparison
tests one lexicographic (score, label) key against another. -/
def insertKey (f : Fin n → R) (i : Fin n) : List (Fin n) → List (Fin n) × Nat
  | [] => ([i], 0)
  | j :: js =>
    if f i < f j ∨ (f i = f j ∧ i ≤ j) then (i :: j :: js, 1)
    else
      let out := insertKey f i js
      (j :: out.1, out.2 + 1)

def insertion (f : Fin n → R) : List (Fin n) → List (Fin n) × Nat
  | [] => ([], 0)
  | i :: is =>
    let tail := insertion f is
    let out := insertKey f i tail.1
    (out.1, tail.2 + out.2)

omit [Field R] [OrderedRing R] in
private theorem insert_spec (f : Fin n → R) (i : Fin n) (l : List (Fin n))
    (ok : l.Pairwise (before f)) :
    let out := insertKey f i l
    out.1.Perm (i :: l) ∧ out.1.Pairwise (before f) ∧ out.2 ≤ l.length := by
  induction l with
  | nil => simp [insertKey]
  | cons j js ih =>
    obtain ⟨prior, rest⟩ := List.pairwise_cons.mp ok
    obtain ⟨p, s, t⟩ := ih rest
    rw [insertKey]
    split
    · rename_i h
      refine ⟨List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, ok⟩, Nat.succ_pos _⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | mem
      · exact h
      have u := prior k mem
      unfold before at u ⊢
      grind
    · rename_i h
      refine ⟨(p.cons j).trans (List.Perm.swap _ _ _),
        List.pairwise_cons.mpr ⟨?_, s⟩, Nat.succ_le_succ t⟩
      intro k hk
      rcases List.mem_cons.mp (p.mem_iff.mp hk) with rfl | mem
      · unfold before; grind
      exact prior k mem

omit [Field R] [OrderedRing R] in
private theorem insertion_spec (f : Fin n → R) (l : List (Fin n)) :
    let out := insertion f l
    out.1.Perm l ∧ out.1.Pairwise (before f) ∧ 2*out.2 + l.length ≤ l.length^2 := by
  induction l with
  | nil => simp [insertion]
  | cons i is ih =>
    obtain ⟨p, s, t⟩ := ih
    obtain ⟨new, ok, count⟩ := insert_spec f i _ s
    rw [insertion]
    refine ⟨new.trans (p.cons i), ok, ?_⟩
    rw [p.length_eq] at count
    simp only [List.length_cons]
    grind

omit [Field R] [OrderedRing R] in
/-- The modeled sort gives exactly the order used in the proof, with
at most n(n−1)/2 key comparisons, including in the presence of ties. -/
theorem insertion_order (f : Fin n → R) :
    let out := insertion f (List.finRange n)
    out.1 = byValue f ∧ 2*out.2 + n ≤ n^2 := by
  obtain ⟨p, s, t⟩ := insertion_spec f (List.finRange n)
  rw [List.length_finRange] at t
  refine ⟨List.Perm.eq_of_pairwise ?_ s (sorted f) (p.trans (perm f).symm), t⟩
  intro i j _ _ ij ji
  unfold before at ij ji
  grind

end Insertion

/-- A forward scan through the baseline positions of successive flag
labels. Charge a running maximum and a cut test every time. At each
noncut charge one comparison of cached losses (no short-circuiting).
Positions are one-based. -/
def cutTests (k high : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps =>
    let top := max high p
    (if top = k+1 then 2 else 3) + cutTests (k+1) top ps

theorem cut_bound (k high : Nat) (positions : List Nat) :
    cutTests k high positions ≤ 3 * positions.length := by
  induction positions generalizing k high with
  | nil => simp [cutTests]
  | cons p ps ih =>
    have e := ih (k+1) (max high p)
    rw [cutTests, List.length_cons]
    split <;> omega

/-- For N rows and m outputs, form XᵀX, WᵀW, the d scales from the
latter diagonal, and then the diagonally scaled input Gram. Each
dense dot product starts at zero. Form both triangles of each Gram. -/
def setup (N m d : Nat) := 2*(N+m)*d^2 + d + 2*d^2

/-- Each requested output uses an independent Cholesky solve with m
right hand sides. Form the full right hand side before both solves. -/
def exportCost (d m p : Nat) :=
  cholesky p + 2*p*d*m + 2*m*triangular p

def exports (n b m : Nat) (budgets : List Nat) :=
  (budgets.map (fun r => exportCost (n*b) m (b*(n-r)))).sum

def retainedSum (n b : Nat) (budgets : List Nat) :=
  (budgets.map (fun r => b*(n-r))).sum

theorem export_count (d m p : Nat) :
    exportCost d m p = cholesky p + 2*p*d*m + 2*m*p^2 := by
  rw [exportCost, triangular_count]

private theorem export_bounds (d m p : Nat) (le : p ≤ d) :
    2*m*d*p ≤ exportCost d m p ∧ exportCost d m p ≤ d^3 + 4*m*d*p := by
  have cubes := Nat.pow_le_pow_left le 3
  have small := chol_le p
  have sq := Nat.mul_le_mul_left (2*m) (Nat.mul_le_mul_right p le)
  rw [export_count]
  grind

private theorem sum_exports (n b m : Nat) (budgets : List Nat) :
    let d := n*b
    let P := retainedSum n b budgets
    2*m*d*P ≤ exports n b m budgets ∧
    exports n b m budgets ≤ budgets.length*d^3 + 4*m*d*P := by
  unfold exports retainedSum
  induction budgets with
  | nil => simp
  | cons r rs ih =>
    have h : b*(n-r) ≤ n*b := by
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ (Nat.sub_le n r)
    have one := export_bounds (n*b) m _ h
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    grind

theorem exports_bounds (n b m : Nat) (budgets : List Nat)
    (nd : budgets.Nodup) (valid : ∀ r ∈ budgets, r ≤ n) :
    let d := n*b
    let P := retainedSum n b budgets
    2*m*d*P ≤ exports n b m budgets ∧
    exports n b m budgets ≤ d^3*2^n + 4*m*d*P := by
  intro d P
  obtain ⟨lo, hi⟩ := sum_exports n b m budgets
  refine ⟨lo, Nat.le_trans hi (Nat.add_le_add_right ?_ _)⟩
  have l := nd.length_le_of_subset (l₂ := List.range (n+1))
    (fun r mem => List.mem_range.mpr (Nat.lt_succ_of_le (valid r mem)))
  rw [List.length_range] at l
  have power (i : Nat) : i + 1 ≤ 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  rw [Nat.mul_comm (d^3)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans l (power n))

/-- For each slope, subtract the two costs and the two supplied
lattice ranks, then divide. Each stack test computes two slopes.
Add insertion comparisons and the chosen guard's comparison charge. -/
def overhead (hw : 0 < w) (C : Mask n → R) (f : Fin n → R) (g : Nat) :=
  let reps := (buckets n w).map fun t => pick C t.1 t.2
  let h := hullTests (reps.map (point (Mask.domain n w hw) C))
  6*h + (insertion f (List.finRange n)).2 + g

/-- Two arrays of prefix maxima, two arrays of cross tests, and all
interior loss comparisons, computed eagerly. -/
def reachTests (n : Nat) := 2*n + 2*n + (n-1)

theorem overhead_bound (b : Nat) (hw : 0 < w) (C : Mask n → R) (f : Fin n → R)
    (g : Nat) (hg : g ≤ reachTests n) (hn : 0 < n) (hb : 0 < b) :
    overhead hw C f g ≤ 2*((n*b)^3 * 2^n) := by
  have tests := (point_counts hw C).2.2
  have sorts := (insertion_order f).2
  have num (k : Nat) : 33*k + k^2 ≤ 8*k^3 + 26 := by
    match k with
    | 0 | 1 => decide
    | m+2 => grind
  have grow := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right n hb) 3
  have := num n
  have pow : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have double := Nat.mul_le_mul_left ((n*b)^3) pow
  unfold reachTests at hg
  unfold overhead
  dsimp only
  omega

/-- The arithmetic kernels and key comparisons for a prescribed guard
charge g. Inputs f are cached singleton losses. Memory operations,
indexing, masks, label/rank bookkeeping and Boolean control are free. -/
def work (N m b : Nat) (hw : 0 < w) (C : Mask n → R) (f : Fin n → R)
    (g : Nat) (budgets : List Nat) :=
  setup N m (n*b) + scanWork b hw C + overhead hw C f g + exports n b m budgets

private theorem setup_bounds (N m d : Nat) (h : 0 < N+m) :
    2*((N+m)*d^2) ≤ setup N m d ∧ setup N m d ≤ 5*((N+m)*d^2) := by
  have sq : d ≤ d^2 := Nat.le_pow (by decide)
  have e := Nat.le_mul_of_pos_left (d^2) h
  rw [setup, Nat.mul_assoc 2]
  omega

/-- Two-sided bounds uniform in all dimensions and the requested
subset of budgets. The retained-width term accounts for the dependence
of the export cost on the number of outputs. -/
private theorem any_bounds (N m b : Nat) (hw : 0 < w) (C : Mask n → R) (f : Fin n → R)
    (g : Nat) (budgets : List Nat) (hg : g ≤ reachTests n)
    (nd : budgets.Nodup) (valid : ∀ r ∈ budgets, r ≤ n)
    (hn : 0 < n) (hb : 0 < b) (h : 0 < N+m) :
    let d := n*b
    let B := (N+m)*d^2 + d^3*2^n + m*d*retainedSum n b budgets
    B ≤ 24 * work N m b hw C f g budgets ∧
    work N m b hw C f g budgets ≤ 12 * B := by
  intro d B
  have initial := setup_bounds N m (n*b) h
  have scan := scan_bounds b hw C hn hb
  have other := overhead_bound b hw C f g hg hn hb
  have out := exports_bounds n b m budgets nd valid
  dsimp only at scan out
  rw [Nat.mul_assoc 2 m, Nat.mul_assoc 2 (m*(n*b)),
      Nat.mul_assoc 4 m, Nat.mul_assoc 4 (m*(n*b))] at out
  unfold B d work
  omega

/-- Algorithm 2. Supply one baseline position per flag label. -/
theorem full_bounds (N m b : Nat) (hw : 0 < w) (C : Mask n → R) (f : Fin n → R)
    (positions budgets : List Nat) (len : positions.length = n)
    (nd : budgets.Nodup) (valid : ∀ r ∈ budgets, r ≤ n)
    (hn : 0 < n) (hb : 0 < b) (h : 0 < N+m) :
    let d := n*b
    let B := (N+m)*d^2 + d^3*2^n + m*d*retainedSum n b budgets
    B ≤ 24 * work N m b hw C f (cutTests 0 0 positions) budgets ∧
    work N m b hw C f (cutTests 0 0 positions) budgets ≤ 12 * B := by
  have bound := cut_bound 0 0 positions
  apply any_bounds N m b hw C f _ budgets _ nd valid hn hb h
  unfold reachTests
  omega

/-- Algorithm 5 with both crossing tests charged at all n transitions. -/
theorem reach_bounds (N m b : Nat) (hw : 0 < w) (C : Mask n → R) (f : Fin n → R)
    (budgets : List Nat)
    (nd : budgets.Nodup) (valid : ∀ r ∈ budgets, r ≤ n)
    (hn : 0 < n) (hb : 0 < b) (h : 0 < N+m) :
    let d := n*b
    let B := (N+m)*d^2 + d^3*2^n + m*d*retainedSum n b budgets
    B ≤ 24 * work N m b hw C f (reachTests n) budgets ∧
    work N m b hw C f (reachTests n) budgets ≤ 12 * B := by
  exact any_bounds N m b hw C f _ budgets (Nat.le_refl _) nd valid hn hb h

/-- If every fit is exported the retained-width sum is d(n+1)/2. -/
theorem retained_all (n b : Nat) :
    2 * retainedSum n b (List.range (n+1)) = n*b*(n+1) := by
  induction n with
  | zero => simp [retainedSum]
  | succ n ih =>
    unfold retainedSum at ih ⊢
    rw [List.range_succ_eq_map (n := n+1), List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    grind

/-- All-budget dense exports alone charge at least m d² (n+1). -/
theorem exports_all (n b m : Nat) :
    let d := n*b
    let E := exports n b m (List.range (n+1))
    m*d^2*(n+1) ≤ E ∧ E ≤ d^3*2^n + 2*m*d^2*(n+1) := by
  intro d E
  obtain ⟨lo, hi⟩ := exports_bounds n b m (List.range (n+1)) List.nodup_range
    (fun _ mem => Nat.le_of_lt_succ (List.mem_range.mp mem))
  have eq : 2*m*d*retainedSum n b (List.range (n+1)) = m*d^2*(n+1) := by
    calc
      _ = m*d*(2*retainedSum n b (List.range (n+1))) := by grind
      _ = m*d^2*(n+1) := by rw [retained_all]; unfold d; grind
  unfold d E at *
  grind

end LatticeFiltration.NeuralScan
