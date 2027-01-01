import LatticeFiltration.NeuralPruning

/-!
Chapter CCXXVIII, Theorem 4. Use additive log-volume errors per rank
for persistence, multiplicative squared-length errors for performance.
The poset may consist of coordinate sections or all rational spans.
-/
namespace LatticeFiltration.NeuralCalibration
open Lean.Grind Std
open LatticeFiltration.NeuralPruning

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

section Prices
variable {L : Type} [LE L]

/-- Only the meet, join and rank laws used in the proof. -/
structure Domains (L R : Type) [LE L] [LE R] [LT R] [Field R] where
  rank : L → R
  meet : L → L → L
  join : L → L → L
  left : ∀ X Y, meet X Y ≤ X
  right : ∀ X Y, Y ≤ join X Y
  lift : ∀ X Y, X ≤ join X Y
  modular : ∀ X Y, rank (join X Y) - rank Y = rank X - rank (meet X Y)
  separated : ∀ X Y, X ≠ Y →
    0 < rank X - rank (meet X Y) ∨ 0 < rank (join X Y) - rank X
  lowerRank : ∀ X Y, 0 ≤ rank X - rank (meet X Y)
  upperRank : ∀ X Y, 0 ≤ rank (join X Y) - rank X

variable (D : Domains L R)

def Submod (C : L → R) : Prop :=
  ∀ X Y, C (D.join X Y) - C Y ≤ C X - C (D.meet X Y)

def Wins (C : L → R) (p : R) (X : L) : Prop :=
  ∀ Y, C X - p * D.rank X ≤ C Y - p * D.rank Y

def Exposes (C : L → R) (p : R) (X : L) : Prop :=
  ∀ Y, X ≠ Y → C X - p * D.rank X < C Y - p * D.rank Y

def Greatest (C : L → R) (p : R) (X : L) : Prop :=
  Wins D C p X ∧ ∀ Y, C Y - p * D.rank Y ≤ C X - p * D.rank X → Y ≤ X

/-- The measured nested increments move between two additive bounds.
These are half the logs of the two squared-metric factors. -/
def Within (C F : L → R) (l u : R) : Prop :=
  ∀ X Y, X ≤ Y →
    l*(D.rank Y-D.rank X) ≤ (F Y-F X) - (C Y-C X) ∧
    (F Y-F X) - (C Y-C X) ≤ u*(D.rank Y-D.rank X)

variable {D} {C F : L → R} {p l u : R} {X Y : L}

section Comparison
variable [IsPartialOrder L]

/-- Move a price by the upper error allowance. At a tie it matters
which of the two minimizers is the greatest one. -/
theorem included (cost : Submod D C) (err : Within D C F l u)
    (x : Wins D C (p-u) X) (y : Greatest D F p Y) : X ≤ Y := by
  apply le_trans (D.lift X Y)
  apply y.2
  have inc := (err Y (D.join X Y) (D.right X Y)).2
  have sub := cost X Y
  have opt := x (D.meet X Y)
  have mod := D.modular X Y
  have eq : (p-u)*(D.rank (D.join X Y)-D.rank Y) =
      (p-u)*(D.rank X-D.rank (D.meet X Y)) := by rw [mod]
  grind

/-- Both sides of the comparison of greatest minimizers. -/
theorem sandwich {A B : R → L} (c : Submod D C) (f : Submod D F)
    (err : Within D C F l u)
    (a : ∀ t, Greatest D C t (A t)) (b : ∀ t, Greatest D F t (B t)) (t : R) :
    A (t-u) ≤ B t ∧ B t ≤ A (t-l) := by
  have rev : Within D F C (-u) (-l) := by
    intro X Y h
    obtain ⟨hl,hu⟩ := err X Y h
    grind
  have opt : Wins D F (t-l-(-l)) (B t) := by
    rw [show t-l-(-l) = t by grind]
    exact (b t).1
  exact ⟨included c err (a _).1 (b t), included f rev opt (a _)⟩

/-- The entry price is the first price at which a marked domain is
included. No enumeration or uniqueness at wall prices is required. -/
theorem entry_bounds {A B : R → L} {s t : R} (c : Submod D C) (f : Submod D F)
    (err : Within D C F l u)
    (a : ∀ r, Greatest D C r (A r)) (b : ∀ r, Greatest D F r (B r))
    (enter : ∀ r, X ≤ A r ↔ s ≤ r) (measured : ∀ r, X ≤ B r ↔ t ≤ r) :
    s+l ≤ t ∧ t ≤ s+u := by
  have low := (enter (t-l)).mp (le_trans ((measured t).mpr (le_refl _))
    (sandwich c f err a b t).2)
  have high := (measured (s+u)).mp (le_trans ((enter (s+u-u)).mpr (by grind))
    (sandwich c f err a b (s+u)).1)
  grind

end Comparison

/-- Any interior price in the shortened interval works, also against
competitors incomparable with the proposed stage. -/
theorem stable {s t : R} (left : Wins D C s X) (right : Wins D C t X)
    (f : Submod D F) (err : Within D C F l u)
    (low : s+u < p) (high : p < t+l) : Exposes D F p X := by
  intro Y diff
  have dec := left (D.meet X Y)
  have inc := right (D.join X Y)
  have lo := (err (D.meet X Y) X (D.left X Y)).2
  have hi := (err X (D.join X Y) (D.lift X Y)).1
  have sub := f X Y
  have mod := D.modular X Y
  have eq : p*(D.rank (D.join X Y)-D.rank Y) =
      p*(D.rank X-D.rank (D.meet X Y)) := by rw [mod]
  have dp : 0 < p-s-u := by grind
  have ep : 0 < t+l-p := by grind
  have dn := OrderedRing.mul_nonneg (le_of_lt dp) (D.lowerRank X Y)
  have en := OrderedRing.mul_nonneg (le_of_lt ep) (D.upperRank X Y)
  rcases D.separated X Y diff with d | e
  · have := OrderedRing.mul_pos dp d
    grind
  · have := OrderedRing.mul_pos ep e
    grind

/-- Sharpness requires a *single* allowed perturbation attaining both
opposite shifts on the adjacent sections. For the Gram problem this is
the metric rescaled on the stage and its orthogonal complement. -/
theorem persistence_iff {s t : R} {allowed : (L → R) → Prop}
    (left : Wins D C s X) (right : Wins D C t X)
    (control : ∀ H, allowed H → Submod D H ∧ Within D C H l u)
    (attain : ∃ H A B, allowed H ∧
      0 < D.rank X-D.rank A ∧ 0 < D.rank B-D.rank X ∧
      H X-H A = (s+u)*(D.rank X-D.rank A) ∧
      H B-H X = (t+l)*(D.rank B-D.rank X)) :
    (∀ H, allowed H → ∃ q, Exposes D H q X) ↔ u-l < t-s := by
  constructor
  · intro survive
    obtain ⟨H,A,B,ok,pa,pb,ea,eb⟩ := attain
    obtain ⟨q,hq⟩ := survive H ok
    have za := hq A (by intro h; rw [h] at pa; grind)
    have zb := hq B (by intro h; rw [h] at pb; grind)
    have lq : s+u < q := by
      by_cases h : q ≤ s+u
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt pa)
        grind
      grind
    have rq : q < t+l := by
      by_cases h : t+l ≤ q
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt pb)
        grind
      grind
    grind
  · intro gap H ok
    obtain ⟨f,err⟩ := control H ok
    let q := (s+u+t+l)/2
    have mid : q*2 = s+u+t+l := Field.div_mul_cancel (by grind)
    exact ⟨q, stable left right f err (by grind) (by grind)⟩

end Prices

/-- If every possible refit obeys the quadratic comparison, minimization
preserves both factors. Also bound the true cost of the measured refit. -/
theorem refit {A : Type} {q f : A → R} {x y : A} {l u : R}
    (pl : 0 < l) (compare : ∀ z, l*q z ≤ f z ∧ f z ≤ u*q z)
    (trueMin : ∀ z, q x ≤ q z) (measuredMin : ∀ z, f y ≤ f z) :
    l*q x ≤ f y ∧ f y ≤ u*q x ∧ l*q y ≤ u*q x := by
  have monotone := OrderedRing.mul_le_mul_of_nonneg_left (trueMin y) (le_of_lt pl)
  have lower := (compare y).1
  have upper := (compare x).2
  have best := measuredMin x
  exact ⟨le_trans monotone lower, le_trans best upper, le_trans lower (le_trans best upper)⟩

/-- All budgets, using the measured ordering and population refits.
The multiplicative scale comparison is the exponentiated entry bound. -/
theorem measured_order {ι : Type} {X Y : List ι} {a b K l u : R} {measured : ι → R}
    (M : Layer X a b) (cap : b ≤ a*K) (pl : 0 < l) (pu : 0 < u)
    (bounds : ∀ i ∈ X, l*M.scale i ≤ measured i ∧ measured i ≤ u*M.scale i)
    (sorted : X.Pairwise (fun i j => measured i ≤ measured j)) (sub : Y.Sublist X) :
    4*l*M.loss (X.take Y.length) ≤ u*(K+1)^2*M.loss Y := by
  let S := X.take Y.length
  have subS : S.Sublist X := List.take_sublist _ _
  have small : total measured S ≤ total measured Y := prefix_min measured sorted sub
  have low := sum_compare M.scale measured l 1 S (by
    intro i hi
    rw [Semiring.one_mul]
    exact (bounds i (subS.subset hi)).1)
  have high := sum_compare measured M.scale 1 u Y (by
    intro i hi
    rw [Semiring.one_mul]
    exact (bounds i (sub.subset hi)).2)
  have h := OrderedRing.mul_le_mul_of_nonneg_left (M.estimates cap subS).1 (le_of_lt pl)
  have k := OrderedRing.mul_le_mul_of_nonneg_left (M.estimates cap sub).2.2 (le_of_lt pu)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
  change a * (4*l*M.loss S) ≤ _
  grind

/-- With measured refits, evaluate the condition number in the measured
metric. No agreement of the two orderings is required. -/
theorem measured_fit {ι : Type} {X Y : List ι} {a b K l u x y : R}
    (M : Layer X a b) (cap : b ≤ a*K)
    (sorted : X.Pairwise (fun i j => M.scale i ≤ M.scale j)) (sub : Y.Sublist X)
    (fit : l*x ≤ M.loss (X.take Y.length)) (rival : M.loss Y ≤ u*y) :
    4*l*x ≤ u*(K+1)^2*y := by
  have bound := (M.all_budgets cap sorted sub).2.2
  have h := OrderedRing.mul_le_mul_of_nonneg_left rival
    (show 0 ≤ (K+1)^2 from OrderedRing.sq_nonneg)
  grind

/-- Final finite-sample step. The fourth-moment identity and Markov
bound enter with denominators cleared. -/
theorem sample_budget {bad N ε η M₄ d : R} (n : 0 < N) (e : 0 < ε)
    (markov : bad * ε^2 * N ≤ M₄ - d)
    (size : M₄ - d ≤ η * ε^2 * N) : bad ≤ η := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right
    (OrderedRing.mul_pos (OrderedRing.sq_pos (show ε ≠ 0 by grind)) n)).mp
  grind

end LatticeFiltration.NeuralCalibration
