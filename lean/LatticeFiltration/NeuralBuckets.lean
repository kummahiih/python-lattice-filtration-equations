import LatticeFiltration.NeuralRefinement

/-!
Enumerate all subsets of the group labels and bucket them by decreasing
rank. This exact executable specification supplies all three table
hypotheses of the grouped pruning theorem.
-/

namespace LatticeFiltration.NeuralBuckets
open Std Lean.Grind NeuralGroupFlag NeuralCalibration NeuralRefinement NeuralRefit NeuralHierarchy

variable {n : Nat}

def extend (b : Bool) (A : Mask n) : Mask (n+1) :=
  ⟨Fin.cases (motive := fun _ => Bool) b A.bit⟩

def masks : (n : Nat) → List (Mask n)
  | 0 => [⟨fun _ => false⟩]
  | n+1 =>
    let l := masks n
    l.map (extend false) ++ l.map (extend true)

private theorem ext {A B : Mask n} (h : ∀ i, A.bit i = B.bit i) : A = B := by
  have e := funext h
  cases A
  cases B
  exact congrArg Mask.mk e

theorem complete (A : Mask n) : A ∈ masks n := by
  induction n with
  | zero =>
    rw [masks, List.mem_singleton]
    exact ext fun i => Fin.elim0 i
  | succ n ih =>
    let tail : Mask n := ⟨fun i => A.bit i.succ⟩
    have e : extend (A.bit 0) tail = A := by
      apply ext
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [extend, Fin.cases_succ, tail]
    rw [masks, List.mem_append]
    cases h : A.bit 0
    · exact .inl (List.mem_map.mpr ⟨tail, ih tail, h ▸ e⟩)
    · exact .inr (List.mem_map.mpr ⟨tail, ih tail, h ▸ e⟩)

theorem distinct (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    have inj (b : Bool) : ((masks n).map (extend b)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ ih
      intro A B diff h
      apply diff
      apply ext
      intro i
      have eq := congrArg (fun x : Mask (n+1) => x.bit i.succ) h
      simpa only [extend, Fin.cases_succ] using eq
    rw [masks, List.nodup_append]
    refine ⟨inj false, inj true, ?_⟩
    intro A a B b h
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp a
    obtain ⟨Y, _, rfl⟩ := List.mem_map.mp b
    have eq : false = true := congrArg (fun x : Mask (n+1) => x.bit 0) h
    contradiction

theorem count (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [masks, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

section Group
variable {α R : Type} [LT R] [DecidableLT R] [DecidableEq R]
abbrev Rows (α : Type) := List (α × List α)

def entries (rows : Rows α) : List α := rows.flatMap (fun t => t.1 :: t.2)

def put (f : α → R) (a : α) : Rows α → Rows α
  | [] => [(a, [])]
  | t :: ts =>
    if f t.1 < f a then (a, []) :: t :: ts
    else if f t.1 = f a then (a, t.1 :: t.2) :: ts
    else t :: put f a ts

def bins (f : α → R) : List α → Rows α
  | [] => []
  | a :: xs => put f a (bins f xs)

private theorem put_perm (f : α → R) (a : α) (rows : Rows α) :
    (entries (put f a rows)).Perm (a :: entries rows) := by
  induction rows with
  | nil => exact List.Perm.refl _
  | cons t ts ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    split
    · exact List.Perm.refl _
    exact ((ih.append_left (t.1 :: t.2)).trans List.perm_middle)

theorem bins_perm (f : α → R) (xs : List α) : (entries (bins f xs)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact (put_perm _ a _).trans (ih.cons a)


def Same (f : α → R) (rows : Rows α) : Prop :=
  ∀ t ∈ rows, ∀ b ∈ t.1 :: t.2, f b = f t.1

def Descending (f : α → R) (rows : Rows α) : Prop :=
  rows.Pairwise (fun a b => f b.1 < f a.1)

private theorem homogeneous {f : α → R} {rows : Rows α} (a : α) (h : Same f rows) :
    Same f (put f a rows) := by
  induction rows with
  | nil => simp [Same, put]
  | cons t ts ih =>
    have first := h t List.mem_cons_self
    have tail : Same f ts := fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [put]
    split
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · simp
      · exact h s mem
    split
    · rename_i eq
      intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | old
        · rfl
        exact (first b old).trans eq
      · exact tail s mem
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · exact first
    exact ih tail s mem

variable [LE R] [LawfulOrderLT R] [IsLinearOrder R]

private theorem descending {f : α → R} {rows : Rows α} (a : α)
    (same : Same f rows) (desc : Descending f rows) : Descending f (put f a rows) := by
  induction rows with
  | nil => simp [Descending, put]
  | cons t ts ih =>
    obtain ⟨top, rest⟩ := List.pairwise_cons.mp desc
    have tail : Same f ts := fun s hs => same s (List.mem_cons_of_mem _ hs)
    rw [put]
    split
    · rename_i lt
      refine List.pairwise_cons.mpr ⟨?_, desc⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · exact lt
      exact lt_trans (top s mem) lt
    rename_i ge
    split
    · rename_i eq
      refine List.pairwise_cons.mpr ⟨?_, rest⟩
      intro s mem
      change f s.1 < f a
      rw [← eq]
      exact top s mem
    rename_i ne
    refine List.pairwise_cons.mpr ⟨?_, ih tail rest⟩
    intro s hs
    have hit : s.1 ∈ entries (put f a ts) :=
      List.mem_flatMap.mpr ⟨s, hs, List.mem_cons_self⟩
    rcases List.mem_cons.mp ((put_perm f a ts).mem_iff.mp hit) with eq | mem
    · rw [eq]
      grind
    obtain ⟨r, hr, inner⟩ := List.mem_flatMap.mp mem
    rw [tail r hr s.1 inner]
    exact top r hr

theorem grouped (f : α → R) (xs : List α) :
    Same f (bins f xs) ∧ Descending f (bins f xs) := by
  induction xs with
  | nil => simp [Same, Descending, bins]
  | cons a xs ih => exact ⟨homogeneous a ih.1, descending a ih.1 ih.2⟩

end Group


variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLT R] [DecidableEq R]

def buckets (n : Nat) (w : R) : Rows (Mask n) := bins (Mask.rank w) (masks n)

omit [OrderedRing R] in
/-- Across the buckets each mask occurs exactly once. Every row is
nonempty by construction, with strictly decreasing ranks across rows. -/
theorem buckets_spec (n : Nat) (w : R) :
    let rows := buckets n w
    (entries rows).Nodup ∧ (entries rows).length = 2^n ∧
    (∀ A, ∃ t ∈ rows, A ∈ t.1 :: t.2) ∧
    (∀ t ∈ rows, ∀ A ∈ t.1 :: t.2, Mask.rank w A = Mask.rank w t.1) ∧
    rows.Pairwise (fun a b => Mask.rank w b.1 < Mask.rank w a.1) := by
  intro rows
  have p : (entries rows).Perm (masks n) := bins_perm _ _
  have g := grouped (Mask.rank w) (masks n)
  exact ⟨p.symm.nodup (distinct n), p.length_eq.trans (count n),
    fun A => List.mem_flatMap.mp (p.mem_iff.mpr (complete A)), g.1, g.2⟩

variable {ι μ ω : Type} [DecidableEq ι] [DecidableLE R]

/-- Guarded deletion sets at all budgets. The rank buckets, canonical
candidate and singleton-refit baseline are computed internally. -/
def run (N : List ω) (x : ι → ω → R)
    (O : List μ) (I : List ι) (label : ι → Fin n) (W : μ → ι → R)
    {w : R} (hw : 0 < w) (C : Mask n → R) : Nat → List (Fin n) :=
  let S := compute (Mask.domain n w hw) C (buckets n w)
  guardedPath N x O I label W (baseline N x O I label W) (order S)

/-- With distinct input labels, a positive common group width and a
submodular cost, enumeration through guarded refitting needs no supplied
rank tables or group orders. The cost function itself is an input.
All distortion comparisons use the same calibration rows. -/
theorem run_spec (N : List ω) (x : ι → ω → R)
    (O : List μ) (I : List ι) (label : ι → Fin n) (W : μ → ι → R)
    (nd : I.Nodup) {w : R} (hw : 0 < w) (C : Mask n → R)
    (sub : Submod (Mask.domain n w hw) C) :
    let D := Mask.domain n w hw
    let S := compute D C (buckets n w)
    let T := order S
    let X := baseline N x O I label W
    let P := run N x O I label W hw C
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
  obtain ⟨_, _, cover, uniform, desc⟩ := buckets_spec n w
  exact prune N x O I label W nd hw C sub (buckets n w) cover uniform desc

end LatticeFiltration.NeuralBuckets
