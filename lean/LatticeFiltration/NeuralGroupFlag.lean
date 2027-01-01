import LatticeFiltration.NeuralAlgorithm
import LatticeFiltration.NeuralCalibration

/-!
CCXXVIII. Mark entire groups of input columns. A domain is a set of
groups, ordered by inclusion. Rank counts groups (or columns for equal
widths), and cost is half the log determinant on their union. The
submodular cost is supplied. The abstract rank laws are proved for
finite Boolean masks. All arithmetic and order tests are exact.
-/

namespace LatticeFiltration.NeuralGroupFlag

open Lean.Grind Std NeuralCalibration

variable {L R : Type} [LE L] [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {D : Domains L R} {C : L → R} {X Y : L} {p q : R}

/-- At any price both lattice operations preserve winners.
The modular rank makes the price contributions cancel exactly. -/
theorem tied (sub : Submod D C) (x : Wins D C p X) (y : Wins D C p Y) :
    Wins D C p (D.meet X Y) ∧ Wins D C p (D.join X Y) := by
  have a := x (D.meet X Y)
  have b := y (D.join X Y)
  have c := sub X Y
  have h := D.modular X Y
  have e : p*(D.rank (D.join X Y) - D.rank Y) =
      p*(D.rank X - D.rank (D.meet X Y)) := by rw [h]
  constructor
  · intro Z
    have := x Z
    grind
  · intro Z
    have := y Z
    grind

/-- All winners at a strictly lower price precede all winners at a
higher price. For group sets, strict rank monotonicity on proper
subsets supplies the extra rank condition. -/
theorem price_order [IsPartialOrder L] (sub : Submod D C)
    (strict : ∀ A B, A ≤ B → D.rank A = D.rank B → A = B)
    (lt : p < q) (x : Wins D C p X) (y : Wins D C q Y) : X ≤ Y := by
  have small := x (D.meet X Y)
  have large := y (D.join X Y)
  have c := sub X Y
  have mod := D.modular X Y
  have e : p*(D.rank (D.join X Y) - D.rank Y) =
      p*(D.rank X - D.rank (D.meet X Y)) := by rw [mod]
  have eq : D.rank Y = D.rank (D.join X Y) := by
    apply Classical.byContradiction
    intro ne
    have nn := D.lowerRank X Y
    have := OrderedRing.mul_pos (show 0 < q-p by grind)
      (show 0 < D.rank (D.join X Y)-D.rank Y by grind)
    grind
  exact le_trans (D.lift X Y) (le_of_eq (strict _ _ (D.right X Y) eq).symm)

/-- A rank at which a price admits no other winning rank has a
unique winner as a labeled set. This removes arbitrary ties from
the per-rank witness table. -/
theorem unique_label (sub : Submod D C) (x : Wins D C p X)
    (only : ∀ Y, Wins D C p Y → D.rank Y = D.rank X) : Exposes D C p X := by
  intro Y ne
  apply Classical.byContradiction
  intro fail
  have y : Wins D C p Y := by
    intro Z
    have := x Z
    grind
  have pair := tied sub x y
  have a := only _ pair.1
  have b := only _ pair.2
  have h := D.separated X Y ne
  grind

/-- A strict increase in exposed ranks forces a strict increase in
their supporting prices. Inclusion uses only the strict support of
the larger set on the join. -/
theorem exposed_order [IsPartialOrder L] (sub : Submod D C)
    (x : Exposes D C p X) (y : Exposes D C q Y) (rank : D.rank X < D.rank Y) :
    p < q ∧ X ≤ Y := by
  have neq : X ≠ Y := by intro h; rw [h] at rank; grind
  have t := x Y neq
  have u := y X (Ne.symm neq)
  have lt : p < q := by
    apply Classical.byContradiction
    intro fail
    have := OrderedRing.mul_nonneg (show 0 ≤ p-q by grind)
      (show 0 ≤ D.rank Y-D.rank X by grind)
    grind
  refine ⟨lt, ?_⟩
  have small : C X-p*D.rank X ≤ C (D.meet X Y)-p*D.rank (D.meet X Y) := by
    by_cases h : X = D.meet X Y
    · exact le_of_eq (congrArg (fun Z => C Z-p*D.rank Z) h)
    exact le_of_lt (x _ h)
  by_cases same : Y = D.join X Y
  · exact le_trans (D.lift X Y) (le_of_eq same.symm)
  have large := y _ same
  have c := sub X Y
  have mod := D.modular X Y
  have e : p*(D.rank (D.join X Y) - D.rank Y) =
      p*(D.rank X - D.rank (D.meet X Y)) := by rw [mod]
  have := OrderedRing.mul_nonneg (show 0 ≤ q-p by grind)
    (show 0 ≤ D.rank (D.join X Y)-D.rank Y by rw [mod]; exact D.lowerRank X Y)
  grind

def point (D : Domains L R) (C : L → R) (X : L) : NeuralAlgorithm.Point R :=
  ⟨D.rank X, C X⟩

/-- A fixed-price support on the reduced point list exposes exactly
one *labeled* domain in the original problem, and conversely. -/
theorem support_iff (sub : Submod D C) {all kept : List L}
    (complete : ∀ X, X ∈ all)
    (best : ∀ A ∈ all, ∃ B ∈ kept, D.rank B = D.rank A ∧ C B ≤ C A) :
    NeuralAlgorithm.Wins p (point D C X) (kept.map (point D C)) ↔ Exposes D C p X := by
  constructor
  · intro win
    have low (A : L) (mem : A ∈ kept) (neq : point D C A ≠ point D C X) :
        C X - p * D.rank X < C A - p * D.rank A :=
      win.2 _ (List.mem_map.mpr ⟨A, mem, rfl⟩) neq
    have w : Wins D C p X := by
      have allLow := (NeuralAlgorithm.rank_reduction D.rank C all kept
        (fun {_} _ => complete _) best p (C X - p * D.rank X)).mpr (by
          intro A mem
          by_cases eq : point D C A = point D C X
          · exact le_of_eq (congrArg (NeuralAlgorithm.value p) eq.symm)
          exact le_of_lt (low A mem eq))
      exact fun Y => allLow Y (complete Y)
    apply unique_label sub w
    intro Y opt
    obtain ⟨B, mem, h, c⟩ := best Y (complete Y)
    have same : point D C B = point D C X := by
      apply Classical.byContradiction
      intro diff
      have lower := low B mem diff
      have upper := opt X
      rw [h] at lower
      grind
    exact h.symm.trans (congrArg NeuralAlgorithm.Point.rank same)
  · intro ex
    obtain ⟨B, mem, h, c⟩ := best X (complete X)
    have same : X = B := by
      apply Classical.byContradiction
      intro ne
      have := ex B ne
      rw [h] at this
      grind
    refine ⟨List.mem_map.mpr ⟨B, mem, by rw [same]⟩, ?_⟩
    intro z hz ne
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hz
    exact ex A (fun h => ne (congrArg (point D C) h.symm))

variable [DecidableLT R] [DecidableEq R]

/-- Filter the labeled rank witnesses by the exact point stack. The
result uses the same descending order, from the full set to the empty
set for a complete Boolean domain. -/
def flag (D : Domains L R) (C : L → R) (kept : List L) : List L :=
  let v := NeuralAlgorithm.hull (kept.map (point D C))
  kept.filter fun X => v.any fun z => decide (z.rank = D.rank X ∧ z.cost = C X)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem selected {kept : List L} :
    X ∈ flag D C kept ↔ X ∈ kept ∧
      point D C X ∈ NeuralAlgorithm.hull (kept.map (point D C)) := by
  simp only [flag, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨mem, ⟨r,c⟩, hit, eq₁, eq₂⟩
    change r = D.rank X at eq₁
    change c = C X at eq₂
    exact ⟨mem, by subst r; subst c; exact hit⟩
  · rintro ⟨mem, hit⟩
    exact ⟨mem, _, hit, rfl, rfl⟩

/-- The selected witnesses are precisely the labeled sets strictly
exposed by some price, despite ties in individual rank buckets. -/
theorem flag_iff (sub : Submod D C) {all kept : List L}
    (complete : ∀ X, X ∈ all)
    (best : ∀ A ∈ all, ∃ B ∈ kept, D.rank B = D.rank A ∧ C B ≤ C A)
    (desc : kept.Pairwise (fun A B => D.rank B < D.rank A)) :
    X ∈ flag D C kept ↔ ∃ p, Exposes D C p X := by
  have shape : NeuralAlgorithm.Desc (kept.map (point D C)) := List.pairwise_map.mpr desc
  rw [selected, NeuralAlgorithm.hull_iff shape]
  constructor
  · rintro ⟨_, p, w⟩
    exact ⟨p, (support_iff sub complete best).mp w⟩
  · rintro ⟨p, ex⟩
    have win := (support_iff sub complete best).mpr ex
    obtain ⟨B, mem, eq⟩ := List.mem_map.mp win.1
    have same : X = B := by
      apply Classical.byContradiction
      intro ne
      have strict : NeuralAlgorithm.value p (point D C X) <
          NeuralAlgorithm.value p (point D C B) := ex B ne
      rw [eq] at strict
      grind
    exact ⟨same.symm ▸ mem, p, win⟩

/-- Keep the earliest witness in case of a tie. -/
def pick (C : L → R) (a : L) : List L → L
  | [] => a
  | x :: xs => pick C (if C x < C a then x else a) xs

omit [LE L] [Field R] [OrderedRing R] [DecidableEq R] in
theorem pick_spec (C : L → R) (a : L) (xs : List L) :
    pick C a xs ∈ a :: xs ∧ ∀ z ∈ a :: xs, C (pick C a xs) ≤ C z := by
  induction xs generalizing a with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [pick]
    split
    · have h := ih x
      simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
      grind
    · have h := ih a
      simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
      grind

/-- Input is a list of nonempty buckets, each containing the sets of
a given size. The head of a bucket may be any one of its members. -/
def compute (D : Domains L R) (C : L → R) (rows : List (L × List L)) : List L :=
  flag D C (rows.map fun row => pick C row.1 row.2)

/-- End-to-end selection and strict nesting. Sorting ranks in reverse
matches the stack representation. No uniqueness hypotheses on the
chosen representatives, costs or adjacent slopes are needed. -/
theorem group_flag [IsPartialOrder L] (sub : Submod D C)
    (rows : List (L × List L))
    (cover : ∀ X, ∃ t ∈ rows, X ∈ t.1 :: t.2)
    (uniform : ∀ t ∈ rows, ∀ X ∈ t.1 :: t.2, D.rank X = D.rank t.1)
    (sorted : rows.Pairwise (fun a b => D.rank b.1 < D.rank a.1)) :
    let S := compute D C rows
    (∀ X, X ∈ S ↔ ∃ p, Exposes D C p X) ∧
    S.Pairwise (fun A B => D.rank B < D.rank A ∧ B ≤ A ∧ B ≠ A) := by
  let all := rows.flatMap (fun t => t.1 :: t.2)
  let f := fun t : L × List L => pick C t.1 t.2
  have complete : ∀ X, X ∈ all := fun X => List.mem_flatMap.mpr (cover X)
  have size (t) (ht : t ∈ rows) : D.rank (f t) = D.rank t.1 :=
    uniform t ht _ (pick_spec C t.1 t.2).1
  have best : ∀ A ∈ all, ∃ B ∈ rows.map f, D.rank B = D.rank A ∧ C B ≤ C A := by
    intro A mem
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp mem
    exact ⟨f t, List.mem_map.mpr ⟨t, ht, rfl⟩,
      (size t ht).trans (uniform t ht A hit).symm, (pick_spec C t.1 t.2).2 A hit⟩
  have desc : (rows.map f).Pairwise (fun A B => D.rank B < D.rank A) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sorted
    intro a b ha hb lt
    rw [size _ ha, size _ hb]
    exact lt
  have iff (X : L) : X ∈ compute D C rows ↔ ∃ p, Exposes D C p X :=
    flag_iff sub complete best desc
  refine ⟨iff, ?_⟩
  have ranks : (compute D C rows).Pairwise (fun A B => D.rank B < D.rank A) :=
    desc.filter _
  apply List.Pairwise.imp_of_mem _ ranks
  intro A B ha hb lt
  obtain ⟨p, x⟩ := (iff B).mp hb
  obtain ⟨q, y⟩ := (iff A).mp ha
  exact ⟨lt, (exposed_order sub x y lt).2, by intro h; rw [h] at lt; grind⟩

/-- Concrete Boolean domain of groups indexed by `Fin n`. -/
structure Mask (n : Nat) where
  bit : Fin n → Bool

namespace Mask

variable {n : Nat}

instance : LE (Mask n) := ⟨fun X Y => ∀ i, X.bit i = true → Y.bit i = true⟩

instance : IsPartialOrder (Mask n) where
  le_refl _ _ h := h
  le_trans _ _ _ ab bc i h := bc i (ab i h)
  le_antisymm A B ab ba := by
    have eq : A.bit = B.bit := by
      funext i
      have := ab i
      have := ba i
      cases h₁ : A.bit i <;> cases h₂ : B.bit i <;> grind
    cases A; cases B; simp_all

def inter (A B : Mask n) : Mask n := ⟨fun i => A.bit i && B.bit i⟩
def union (A B : Mask n) : Mask n := ⟨fun i => A.bit i || B.bit i⟩

private theorem left (A B : Mask n) : inter A B ≤ A :=
  fun _ h => (Bool.and_eq_true _ _ |>.mp h).1

private theorem first (A B : Mask n) : A ≤ union A B := fun i h => by simp [union, h]
private theorem second (A B : Mask n) : B ≤ union A B := fun i h => by simp [union, h]

def count (w : R) (A : Mask n) : List (Fin n) → R
  | [] => 0
  | i :: l => (if A.bit i then w else 0) + count w A l

omit [DecidableLT R] [DecidableEq R] in
private theorem monotone (w : R) (hw : 0 < w) (A B : Mask n) (ab : A ≤ B)
    (l : List (Fin n)) :
    count w A l ≤ count w B l ∧
    (count w A l = count w B l → ∀ i ∈ l, A.bit i = B.bit i) := by
  induction l with
  | nil => simp [count, le_refl]
  | cons i l ih =>
    have h := ab i
    rw [count, count]
    simp only [List.mem_cons]
    split <;> split <;> grind

def rank (w : R) (A : Mask n) : R := count w A (List.finRange n)

omit [DecidableLT R] [DecidableEq R] in
theorem strict (w : R) (hw : 0 < w) (A B : Mask n) (ab : A ≤ B)
    (eq : rank w A = rank w B) : A = B := by
  have e := (monotone w hw A B ab (List.finRange n)).2 eq
  apply le_antisymm ab
  intro i hi
  rw [e i (List.mem_finRange i), hi]

omit [DecidableLT R] [DecidableEq R] in
private theorem modular (w : R) (A B : Mask n) (l : List (Fin n)) :
    count w (union A B) l - count w B l = count w A l - count w (inter A B) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [count, count, count, count]
    have hi : (union A B).bit i = (A.bit i || B.bit i) := rfl
    have hj : (inter A B).bit i = (A.bit i && B.bit i) := rfl
    rw [hi, hj]
    cases A.bit i <;> cases B.bit i <;> simp only [Bool.and_self, Bool.or_self,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false] <;> grind

/-- Setting `w = 1` charges a unit per group. Any positive common
group width may instead be charged per column. -/
def domain (n : Nat) (w : R) (hw : 0 < w) : Domains (Mask n) R where
  rank := rank w
  meet := inter
  join := union
  left := left
  right := second
  lift := first
  modular := fun A B => modular w A B (List.finRange n)
  lowerRank A B := by
    have h : rank w (inter A B) ≤ rank w A := (monotone w hw _ _ (left A B) _).1
    grind
  upperRank A B := by
    have h : rank w A ≤ rank w (union A B) := (monotone w hw _ _ (first A B) _).1
    grind
  separated A B ne := by
    have hi : rank w A ≤ rank w (union A B) := (monotone w hw _ _ (first A B) _).1
    have lo : rank w (inter A B) ≤ rank w A := (monotone w hw _ _ (left A B) _).1
    apply Classical.byContradiction
    intro bad
    have r := strict w hw _ _ (first A B) (by grind)
    have l := strict w hw _ _ (left A B) (by grind)
    have le : inter A B ≤ B := fun _ h => (Bool.and_eq_true _ _ |>.mp h).2
    exact ne (le_antisymm (le_trans (le_of_eq l.symm) le)
      (le_trans (second A B) (le_of_eq r.symm)))

end Mask

section Margins
omit [DecidableLT R] [DecidableEq R]

/-- A measured cost gap strictly above twice the absolute error
certifies the same pairwise ordering in exact arithmetic. -/
theorem bucket_safe {x y a b ε : R} (upper : x ≤ a + ε)
    (lower : b - ε ≤ y) (gap : 2*ε < b-a) : x < y := by grind

/-- At one rank, compare the point with each chord spanning it.
Index the chords by I. The symbols x, y, z are exact ordinates,
a, b, c are measured, and t is the interpolation weight of x.
Only the minimum measured chord margin needs to be separated
from zero. The exact minimizing chord may be different. -/
theorem chord_safe {I : Type} (x z a c t : I → R) (y b ε : R)
    (weight : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (left : ∀ i, a i - ε ≤ x i ∧ x i ≤ a i + ε)
    (mid : b - ε ≤ y ∧ y ≤ b + ε)
    (right : ∀ i, c i - ε ≤ z i ∧ z i ≤ c i + ε)
    (j : I) (least : ∀ i, t j*a j + (1-t j)*c j ≤ t i*a i + (1-t i)*c i)
    (margin : 2*ε < t j*a j + (1-t j)*c j - b ∨
      t j*a j + (1-t j)*c j - b < -(2*ε)) :
    (∀ i, y < t i*x i + (1-t i)*z i) ↔ b < t j*a j + (1-t j)*c j := by
  have nonneg : 0 ≤ ε := by grind
  constructor
  · intro pass
    have := pass j
    have h := weight j
    have l := OrderedRing.mul_le_mul_of_nonneg_left (left j).2 h.1
    have r := OrderedRing.mul_le_mul_of_nonneg_left (right j).2 (show 0 ≤ 1-t j by grind)
    grind
  · intro pass i
    have := least i
    have h := weight i
    have l := OrderedRing.mul_le_mul_of_nonneg_left (left i).1 h.1
    have r := OrderedRing.mul_le_mul_of_nonneg_left (right i).1 (show 0 ≤ 1-t i by grind)
    grind

end Margins

end LatticeFiltration.NeuralGroupFlag
