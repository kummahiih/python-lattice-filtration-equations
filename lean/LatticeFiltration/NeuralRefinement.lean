import LatticeFiltration.NeuralGroupFlag
import LatticeFiltration.NeuralRefit

/-!
From a grouped cost table to a guarded, refitted deletion hierarchy.
The candidate visits the exposed vertices in increasing order and
breaks simultaneous entries by index. The baseline sorts the actual
single-group refitted costs, also breaking ties by index. Only the
candidate is required to pass through every exposed vertex.
-/

namespace LatticeFiltration.NeuralRefinement
open Std Lean.Grind NeuralGroupFlag NeuralCalibration NeuralRefit NeuralHierarchy

variable {n : Nat}

section Sorting
variable {α : Type} [LT α] [DecidableLT α] [DecidableEq α]

/-- Lexicographic order on values and indices. -/
def before (f : Fin n → α) (i j : Fin n) : Prop :=
  f i < f j ∨ (f i = f j ∧ i ≤ j)

def byValue (f : Fin n → α) : List (Fin n) :=
  (List.finRange n).mergeSort fun i j => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))

theorem perm (f : Fin n → α) : (byValue f).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

theorem sorted [LE α] [LawfulOrderLT α] [IsLinearOrder α]
    (f : Fin n → α) : (byValue f).Pairwise (before f) := by
  let le := fun i j => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c
    simp only [le, decide_eq_true_eq]
    grind
  have total : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    grind
  apply List.Pairwise.imp _ (List.pairwise_mergeSort trans total (List.finRange n))
  intro i j h
  simp only [le, decide_eq_true_eq] at h
  exact h

end Sorting

/-- Count stages missing the group. Smaller values enter first. -/
def misses (S : List (Mask n)) (i : Fin n) : Nat :=
  (S.filter fun A => !(A.bit i)).length

def order (S : List (Mask n)) : List (Fin n) := byValue (misses S)

private theorem compare {S : List (Mask n)} (nested : S.Pairwise (fun A B => B ≤ A))
    {A B : Mask n} (a : A ∈ S) (b : B ∈ S) : A ≤ B ∨ B ≤ A := by
  induction S with
  | nil => simp at a
  | cons X l ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp nested
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with rfl | hb
    · exact .inl (le_refl _)
    · exact .inr (le _ hb)
    · exact .inl (le _ ha)
    · exact ih tail ha hb

private theorem misses_lt {S : List (Mask n)} {A : Mask n} {i j : Fin n}
    (above : ∀ B ∈ S, B.bit j = true → B.bit i = true)
    (mem : A ∈ S) (hi : A.bit i = true) (hj : A.bit j = false) :
    misses S i < misses S j := by
  have mono {T : List (Mask n)} (sub : T ⊆ S) : misses T i ≤ misses T j := by
    unfold misses
    induction T with
    | nil => simp
    | cons B T ih =>
      have h := above B (sub List.mem_cons_self)
      have := ih (fun {_} hx => sub (List.mem_cons_of_mem _ hx))
      rw [List.filter_cons, List.filter_cons]
      cases h₁ : B.bit i <;> cases h₂ : B.bit j <;> simp <;> grind
  induction S with
  | nil => simp at mem
  | cons B S ih =>
    have sub : S ⊆ B :: S := fun {_} hx => List.mem_cons_of_mem _ hx
    have le := mono sub
    have h := above B List.mem_cons_self
    rcases List.mem_cons.mp mem with rfl | hx
    · unfold misses at le ⊢
      simp [hi, hj]; omega
    · have lt := ih (fun A a => above A (sub a)) hx (fun H => mono (List.Subset.trans H sub))
      unfold misses at lt ⊢
      rw [List.filter_cons, List.filter_cons]
      cases h₁ : B.bit i <;> cases h₂ : B.bit j <;> simp <;> grind


private theorem filter_prefix {T : List (Fin n)} {A : Mask n}
    (h : T.Pairwise fun i j => A.bit j = true → A.bit i = true) :
    T.take (T.filter A.bit).length = T.filter A.bit := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    obtain ⟨step, tail⟩ := List.pairwise_cons.mp h
    rw [List.filter_cons]
    split
    · rw [List.length_cons, List.take_succ_cons, ih tail]
    · rename_i off
      have empty := List.filter_eq_nil_iff.mpr (show ∀ j ∈ T, ¬ A.bit j = true from
        fun j hj hit => off (step j hj hit))
      simp [empty]

/-- Number of marked groups in this stage. -/
def size (A : Mask n) := ((List.finRange n).filter A.bit).length

/-- Sorting by the number of missed stages orders the groups in entry
order. Within a simultaneous entry the lower index comes first. -/
theorem refine_flag {S : List (Mask n)} (nested : S.Pairwise (fun A B => B ≤ A)) :
    (order S).Perm (List.finRange n) ∧ (order S).Pairwise (before (misses S)) ∧
    ∀ A ∈ S, ∀ i, i ∈ (order S).take (size A) ↔ A.bit i = true := by
  have P : (order S).Perm (List.finRange n) := perm _
  have s : (order S).Pairwise (before (misses S)) := sorted _
  refine ⟨P, s, ?_⟩
  intro A ha i
  have h : (order S).Pairwise (fun j k => A.bit k = true → A.bit j = true) := by
    apply List.Pairwise.imp _ s
    intro j k earlier inside
    cases value : A.bit j with
    | true => rfl
    | false =>
      have hit : ∀ B ∈ S, B.bit j = true → B.bit k = true := by
        intro B hb mem
        rcases compare nested ha hb with ab | ba
        · exact ab k inside
        · have := ba j mem
          rw [value] at this
          contradiction
      have lt := misses_lt hit ha inside value
      unfold before at earlier
      omega
  have len : ((order S).filter A.bit).length = size A := (P.filter A.bit).length_eq
  rw [← len, filter_prefix h, List.mem_filter]
  exact ⟨And.right, fun hit => ⟨P.mem_iff.mpr (List.mem_finRange _), hit⟩⟩

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLT R] [DecidableEq R]
  {ι μ ω : Type} [DecidableEq ι]

/-- The baseline sorts the empirical loss after dropping just one
group and refitting on all remaining inputs. -/
def baseline (N : List ω) (x : ι → ω → R) (O : List μ) (I : List ι)
    (label : ι → Fin n) (W : μ → ι → R) : List (Fin n) :=
  byValue (fun i => groupCost N x O I label W [i])


/-- Exact specification of the grouped pruning algorithm. The
submodular cost and a complete list of group sets by decreasing rank
are supplied. The theorem constructs both orders, refits and splices
them. The objective uses only the supplied finite calibration rows.
The log determinant formula and any floating-point implementation
remain external to this statement. -/
theorem prune [DecidableLE R] (N : List ω) (x : ι → ω → R)
    (O : List μ) (I : List ι) (label : ι → Fin n) (W : μ → ι → R)
    (nd : I.Nodup) {w : R} (hw : 0 < w) (C : Mask n → R)
    (sub : Submod (Mask.domain n w hw) C)
    (rows : List (Mask n × List (Mask n)))
    (cover : ∀ A, ∃ t ∈ rows, A ∈ t.1 :: t.2)
    (uniform : ∀ t ∈ rows, ∀ A ∈ t.1 :: t.2, Mask.rank w A = Mask.rank w t.1)
    (desc : rows.Pairwise (fun a b => Mask.rank w b.1 < Mask.rank w a.1)) :
    let D := Mask.domain n w hw
    let S := compute D C rows
    let T := order S
    let X := baseline N x O I label W
    let P := guardedPath N x O I label W X T
    T.Perm (List.finRange n) ∧ X.Perm (List.finRange n) ∧
    T.Pairwise (before (misses S)) ∧
    X.Pairwise (before (fun i => groupCost N x O I label W [i])) ∧
    (∀ A, A ∈ S ↔ ∃ p, Exposes D C p A) ∧
    (∀ A ∈ S, ∀ i, i ∈ T.take (size A) ↔ A.bit i = true) ∧
    Chain X P ∧ ∀ r, r ≤ n →
      ((P r).Perm (T.take r) ∨ P r = X.take r) ∧
      ∀ V : μ → ι → R,
        let fitted := distortion N x O I (kept I label (P r)) W (groupFit N x I label W (P r))
        fitted = groupCost N x O I label W (P r) ∧
        fitted ≤ distortion N x O I (kept I label (P r)) W V ∧
        fitted ≤ distortion N x O I (kept I label (X.take r)) W V := by
  intro D S T X P
  have stages := group_flag sub rows cover uniform desc
  have nested : S.Pairwise (fun A B => B ≤ A) :=
    stages.2.imp (fun {_ _} h => h.2.1)
  obtain ⟨cand, keys, hit⟩ := refine_flag nested
  have base : X.Perm (List.finRange n) := perm _
  have orig : X.Nodup := base.symm.nodup (List.nodup_finRange n)
  have both := guarded_orders N x O I label W nd orig (cand.trans base.symm)
  refine ⟨cand, base, keys, sorted _, stages.1, hit, both.1, ?_⟩
  intro r hr
  apply both.2 r
  rwa [base.length_eq, List.length_finRange]

end LatticeFiltration.NeuralRefinement
