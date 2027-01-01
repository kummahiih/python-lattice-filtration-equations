import LatticeFiltration.NeuralPruning

/-!
Chapter CCXXVIII. Combining two deletion hierarchies at common sets.
A path records the *set* deleted at each rank as a sublist of the same
enumeration X. The enumeration is in score order for the final theorem.
The candidate may be produced by any procedure. The comparisons use
the same loss function on both paths.
-/

namespace LatticeFiltration.NeuralHierarchy

open Lean.Grind Std

variable {ι R : Type} {X : List ι} {F S : Nat → List ι}

/-- Ranks through the length of X are relevant. Each step adds one label. -/
structure Chain (X : List ι) (P : Nat → List ι) : Prop where
  size : ∀ i, i ≤ X.length → (P i).length = i
  step : ∀ i, i < X.length → (P i).Sublist (P (i+1))
  last : P X.length = X

theorem Chain.nested (f : Chain X F) {i j : Nat} (h : i ≤ j) (hj : j ≤ X.length) :
    (F i).Sublist (F j) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step h ih => exact (ih (by omega)).trans (f.step _ (by omega))

theorem Chain.valid (f : Chain X F) {i : Nat} (hi : i ≤ X.length) :
    (F i).Sublist X := by
  have h := f.nested hi (Nat.le_refl _)
  rwa [f.last] at h

theorem prefixes (X : List ι) : Chain X (fun i => X.take i) where
  size _ hi := List.length_take.trans (Nat.min_eq_left hi)
  step _ _ := List.take_sublist_take_left (by omega)
  last := List.take_length

private theorem sublist_unique {A B : List ι} (nd : X.Nodup)
    (a : A.Sublist X) (b : B.Sublist X) (same : ∀ i, i ∈ A ↔ i ∈ B) :
    A = B := by
  induction X generalizing A B with
  | nil => cases a; cases b; rfl
  | cons x X ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    cases a with
    | cons _ left =>
      cases b with
      | cons _ right => exact ih tail left right same
      | cons_cons _ right => exact False.elim (absent (left.subset ((same x).mpr (by simp))))
    | cons_cons _ left =>
      cases b with
      | cons _ right => exact False.elim (absent (right.subset ((same x).mp (by simp))))
      | cons_cons _ right =>
        congr 1
        apply ih tail left right
        intro i
        by_cases e : i = x
        · subst i
          exact ⟨fun h => False.elim (absent (left.subset h)),
                 fun h => False.elim (absent (right.subset h))⟩
        · simpa [e] using same i

/-- With distinct channel labels an equality test on the two sublists is
exactly a test for common prefix sets, regardless of deletion order. -/
theorem common_set (nd : X.Nodup) (f : Chain X F) (s : Chain X S)
    {r : Nat} (hr : r ≤ X.length) :
    F r = S r ↔ ∀ i, i ∈ F r ↔ i ∈ S r := by
  constructor
  · intro h i; rw [h]
  · exact sublist_unique nd (f.valid hr) (s.valid hr)

variable [LE R]

/-- The two ranks are strictly inside the same segment if there is no
common prefix at or between them. -/
abbrev Linked (F S : Nat → List ι) (i j : Nat) : Prop :=
  ∀ k, k ≤ max i j → min i j ≤ k → F k ≠ S k

/-- The finite gate accepts an interior rank precisely when the candidate
wins or ties on that whole segment. At a common rank either choice agrees. -/
abbrev Accept (d : Nat) (loss : List ι → R) (F S : Nat → List ι) (i : Nat) : Prop :=
  ∀ j, j ≤ d → Linked F S i j → loss (F j) ≤ loss (S j)

variable [DecidableEq ι] [DecidableLE R]

def splice (d : Nat) (loss : List ι → R) (F S : Nat → List ι) (i : Nat) : List ι :=
  if Accept d loss F S i then F i else S i

theorem segment [IsPreorder R] (d : Nat) (loss : List ι → R) (F S : Nat → List ι)
    {l r : Nat} (hr : r ≤ d) (left : F l = S l) (right : F r = S r)
    (inside : ∀ i, l < i → i < r → F i ≠ S i) :
    ∀ i, l ≤ i → i ≤ r → splice d loss F S i =
      if (∀ j, j ≤ r → l ≤ j → loss (F j) ≤ loss (S j)) then F i else S i := by
  intro i lo hi
  by_cases same : F i = S i
  · unfold splice
    split <;> split <;> grind
  have gate : Accept d loss F S i ↔ (∀ j, j ≤ r → l ≤ j → loss (F j) ≤ loss (S j)) := by
    constructor
    · intro ok j jr lj
      by_cases endpt : j = l ∨ j = r
      · rcases endpt with h | h
        · rw [h, left]; exact le_refl _
        · rw [h, right]; exact le_refl _
      have il : l < i := by grind
      have ir : i < r := by grind
      apply ok j (by omega)
      intro k a b
      exact inside k (by omega) (by omega)
    · intro ok j _ link
      have jl : l ≤ j := by
        by_cases b : j < l
        · exact False.elim (link l (by omega) (by omega) left)
        · omega
      have jr : j ≤ r := by
        by_cases b : r < j
        · exact False.elim (link r (by omega) (by omega) right)
        · omega
      exact ok j jr jl
  unfold splice
  split <;> split <;> grind

theorem splice_chain (loss : List ι → R) (f : Chain X F) (s : Chain X S) :
    Chain X (splice X.length loss F S) := by
  constructor
  · intro i hi
    unfold splice
    split
    · exact f.size i hi
    · exact s.size i hi
  · intro i hi
    have fs := f.step i hi
    have ss := s.step i hi
    by_cases start : F i = S i
    · unfold splice
      split <;> split <;> grind
    by_cases stop : F (i+1) = S (i+1)
    · unfold splice
      split <;> split <;> grind
    have same : Accept X.length loss F S i ↔ Accept X.length loss F S (i+1) := by
      constructor
      · intro ok j hj link
        apply ok j hj
        intro k a b
        by_cases h : k = i
        · exact h.symm ▸ start
        · exact link k (by omega) (by omega)
      · intro ok j hj link
        apply ok j hj
        intro k a b
        by_cases h : k = i+1
        · exact h.symm ▸ stop
        · exact link k (by omega) (by omega)
    unfold splice
    split <;> split <;> grind
  · unfold splice
    split
    · exact f.last
    · exact s.last

/-- Every candidate segment that is used wins or ties at every rank
where it is used. Individual better ranks on rejected segments can be lost. -/
theorem splice_le [IsPreorder R] {d i : Nat} (loss : List ι → R)
    (F S : Nat → List ι) (hi : i ≤ d) :
    loss (splice d loss F S i) ≤ loss (S i) := by
  unfold splice
  split
  · rename_i ok
    by_cases h : F i = S i
    · rw [h]; exact le_refl _
    · apply ok i hi
      intro k a b
      have e : k = i := by omega
      exact e.symm ▸ h
  · exact le_refl _

/-- A candidate that dominates throughout is retained as a whole,
including ties. -/
theorem retain {d : Nat} {loss : List ι → R}
    (wins : ∀ i, i ≤ d → loss (F i) ≤ loss (S i)) :
    splice d loss F S = F := by
  funext i
  have ok : Accept d loss F S i := fun j hj _ => wins j hj
  unfold splice
  split
  · rfl
  · contradiction

variable [Field R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Score-sorted X sets the enumeration for all deletion sets. The
candidate only needs to be a chain. All decisions use M.loss, even
if the candidate was computed from an approximate matrix. -/
theorem score_guarantee {a b K : R} (M : NeuralPruning.Layer X a b)
    (cap : b ≤ a*K) (sorted : X.Pairwise (fun i j => M.score i ≤ M.score j))
    (f : Chain X F) :
    let P := splice X.length M.loss F (fun i => X.take i)
    Chain X P ∧ ∀ Y : List ι, Y.Sublist X →
      M.loss (P Y.length) ≤ K * M.loss Y := by
  exact ⟨splice_chain M.loss f (prefixes X),
    fun Y sub => le_trans (splice_le M.loss F (fun i => X.take i) sub.length_le)
      (M.score_order cap sorted sub)⟩

omit [Field R] [OrderedRing R] [IsLinearOrder R] in
/-- A strict defeat at one rank rejects the entire linked segment. -/
theorem splice_reject {d i j : Nat} {loss : List ι → R}
    (link : Linked F S i j) (hj : j ≤ d) (win : loss (S j) < loss (F j)) :
    splice d loss F S i = S i := by
  unfold splice
  split
  · rename_i ok
    exact False.elim ((not_le_of_gt win) (ok j hj link))
  · rfl

/-- In the rescaled Walsh family the score path wins at one deletion.
The determinant test giving a fixed open interval of scales, the
common-prefix information and the four loss evaluations are inputs.
No smaller factor than K works even against the candidate at rank 8. -/
theorem splice_sharp {K p q t : R} (hk : 1 < K) (hp : 0 < p) (eq : q = K*p)
    (threshold : t < 1) (loss : R → List ι → R) (F S : Nat → List ι)
    (link : Linked F S 8 1)
    (family : ∀ σ, t < σ → σ < 1 →
      loss σ (S 1) = σ ∧ loss σ (F 1) = 1 ∧
      loss σ (S 8) = 8*σ/p ∧ loss σ (F 8) = 8/q)
    (C : R) (less : C < K) :
    ∃ σ, t < σ ∧ σ < 1 ∧ splice 16 (loss σ) F S 8 = S 8 ∧
      C * loss σ (F 8) < loss σ (splice 16 (loss σ) F S 8) := by
  have pos : 0 < K := by grind
  have div : C/K*K = C := Field.div_mul_cancel (by grind)
  have small : C/K < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos).mp
    rw [div]; grind
  let a := if t ≤ C/K then C/K else t
  let σ := (a+1)/2
  have both : t < σ ∧ C/K < σ ∧ σ < 1 := by
    have mid : σ*2 = a+1 := Field.div_mul_cancel (by grind)
    have bounds : t ≤ a ∧ C/K ≤ a ∧ a < 1 := by unfold a; split <;> grind
    grind
  obtain ⟨lo, cut, hi⟩ := both
  obtain ⟨s1, f1, s8, f8⟩ := family σ lo hi
  have reject := splice_reject (loss := loss σ) (d := 16) link (by decide)
    (by rw [s1, f1]; exact hi)
  refine ⟨σ, lo, hi, reject, ?_⟩
  rw [reject, s8, f8]
  have pq : 0 < q := eq.symm ▸ OrderedRing.mul_pos pos hp
  have win := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos).mpr cut
  rw [div] at win
  have l : 8/q*q = 8 := Field.div_mul_cancel (by grind)
  have r : 8*σ/p*p = 8*σ := Field.div_mul_cancel (by grind)
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pq).mp
  rw [Semiring.mul_assoc C, l, eq, CommSemiring.mul_comm K p, ← Semiring.mul_assoc, r]
  grind

end LatticeFiltration.NeuralHierarchy
