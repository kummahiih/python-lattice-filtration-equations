import Std

/-!
CCXXVIII. Lower hull of the coordinate log-covolume profile.
The stack is written highest rank first. We work after passing to
logarithms. Comparing slopes by cross powers of positive determinants
and the determinant and refitting formulas are separate written steps.
-/
namespace LatticeFiltration.NeuralAlgorithm

open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {α β : Type}

/-- Among candidates of equal rank, keep just one cost minimizer.
It preserves the attainable minimum at every price. -/
theorem rank_reduction (rank cost : α → R) (all kept : List α)
    (sub : kept ⊆ all) (best : ∀ a ∈ all, ∃ b ∈ kept, rank b = rank a ∧ cost b ≤ cost a)
    (price bound : R) :
    (∀ a ∈ all, bound ≤ cost a - price * rank a) ↔
      ∀ a ∈ kept, bound ≤ cost a - price * rank a := by
  constructor
  · exact fun h a ha => h a (sub ha)
  · intro h a ha
    obtain ⟨b, hb, eq, lo⟩ := best a ha
    have := h b hb
    rw [eq] at this
    grind

/-- At one price, every minimizer on two independent components is
a pair of local minimizers. This includes simultaneous ties. -/
theorem merge_prices (r c : α → R) (s d : β → R) (p : R) (a : α) (b : β) :
    (∀ i j, c a + d b - p*(r a + s b) ≤ c i + d j - p*(r i + s j)) ↔
      (∀ i, c a - p*r a ≤ c i - p*r i) ∧ (∀ j, d b - p*s b ≤ d j - p*s j) := by
  constructor
  · intro h
    exact ⟨fun i => by have := h i b; grind, fun j => by have := h a j; grind⟩
  · rintro ⟨left, right⟩ i j
    have := left i
    have := right j
    grind

/-- One step of the fixed-budget minimum-loss convolution.
Compare all feasible splits, not only exposed ranks. -/
theorem merge_oracle (r : α → Nat) (s : β → Nat) (c : α → R) (d : β → R)
    (left : α → α) (right : β → β)
    (ha : ∀ i, r (left i) = r i ∧ c (left i) ≤ c i)
    (hb : ∀ j, s (right j) = s j ∧ d (right j) ≤ d j)
    (bound : R) (n : Nat) :
    (∀ i j, r i + s j = n → bound ≤ c i + d j) ↔
      ∀ i j, r i + s j = n → bound ≤ c (left i) + d (right j) := by
  constructor
  · intro h i j split
    exact h _ _ (by rw [(ha i).1, (hb j).1, split])
  · intro h i j split
    have := h i j split
    have := (ha i).2
    have := (hb j).2
    grind

structure Point (R : Type) where
  rank : R
  cost : R

def value (p : R) (x : Point R) := x.cost - p*x.rank

/-- Strict support on the list, which has one representative per rank. -/
def Wins (p : R) (a : Point R) (l : List (Point R)) : Prop :=
  a ∈ l ∧ ∀ x ∈ l, x ≠ a → value p a < value p x

def slope (x y : Point R) := (x.cost-y.cost)/(x.rank-y.rank)

def Desc (l : List (Point R)) : Prop := l.Pairwise (fun a b => b.rank < a.rank)

def Convex : List (Point R) → Prop
  | z :: y :: x :: xs => slope y x < slope z y ∧ Convex (y :: x :: xs)
  | _ => True

private theorem compare {z y : Point R} (h : y.rank < z.rank) (p : R) :
    (value p z < value p y ↔ slope z y < p) ∧
    (value p y < value p z ↔ p < slope z y) ∧
    (value p z = value p y ↔ p = slope z y) := by
  have pos : 0 < z.rank-y.rank := by grind
  have eq : slope z y * (z.rank-y.rank) = z.cost-y.cost :=
    Field.div_mul_cancel (by grind)
  have f := (Field.IsOrdered.mul_le_mul_iff_of_pos_right (a := p) (b := slope z y) pos)
  have g := (Field.IsOrdered.mul_le_mul_iff_of_pos_right (b := p) (a := slope z y) pos)
  unfold value
  grind

/-- Whenever the incoming edge has no larger slope, popping the
middle point preserves *every* strictly supporting price. -/
theorem pop {z y x : Point R} {xs : List (Point R)} (zy : y.rank < z.rank)
    (yx : x.rank < y.rank) (bad : ¬ slope y x < slope z y) (p : R) (a : Point R) :
    Wins p a (z :: y :: x :: xs) ↔ Wins p a (z :: x :: xs) := by
  have left := compare zy p
  have right := compare yx p
  have nz : z ≠ y := by grind
  have nx : x ≠ y := by grind
  simp only [Wins, List.mem_cons, forall_eq_or_imp]
  grind

private theorem head_wins {z y : Point R} {xs : List (Point R)}
    (desc : Desc (z :: y :: xs)) (cv : Convex (z :: y :: xs))
    {p : R} (hp : slope z y < p) : Wins p z (z :: y :: xs) := by
  induction xs generalizing z y with
  | nil =>
    have better := (compare ((List.pairwise_cons.mp desc).1 y List.mem_cons_self) p).1.mpr hp
    simp only [Wins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    grind
  | cons x xs ih =>
    obtain ⟨big, tail⟩ := List.pairwise_cons.mp desc
    rw [Convex] at cv
    have better := (compare (big y List.mem_cons_self) p).1.mpr hp
    have rest := ih tail cv.2 (lt_trans cv.1 hp)
    refine ⟨List.mem_cons_self, ?_⟩
    intro w hw ne
    have mem := (List.mem_cons.mp hw).resolve_left ne
    by_cases h : w = y
    · subst w; exact better
    exact lt_trans better (rest.2 w mem h)

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem tail_convex {z : Point R} {l : List (Point R)}
    (cv : Convex (z :: l)) : Convex l := by
  cases l with
  | nil => trivial
  | cons y ys =>
    cases ys with
    | nil => trivial
    | cons x xs =>
      rw [Convex] at cv
      exact cv.2

private theorem between {a b : R} (h : a < b) : ∃ c, a < c ∧ c < b := by
  have pos : (0 : R) < 1 := OrderedRing.zero_lt_one
  have eq : (a+b)/2 * 2 = a+b := Field.div_mul_cancel (by grind)
  exact ⟨(a+b)/2, by grind⟩

/-- Every surviving vertex has a strictly supporting price, including
the two endpoints. -/
theorem exposed {l : List (Point R)} (desc : Desc l) (cv : Convex l)
    {a : Point R} (ha : a ∈ l) : ∃ p, Wins p a l := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons z zs ih =>
    obtain ⟨big, tail⟩ := List.pairwise_cons.mp desc
    have pos : (0 : R) < 1 := OrderedRing.zero_lt_one
    cases zs with
    | nil =>
      have eq := List.mem_singleton.mp ha
      subst a
      exact ⟨0, by simp [Wins]⟩
    | cons y ys =>
      have high := big y List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | rest
      · exact ⟨slope a y + 1, head_wins desc cv (by grind)⟩
      have step (p : R) (h : Wins p a (y :: ys)) (low : p < slope z y) :
          Wins p a (z :: y :: ys) := by
        have better := (compare high p).2.1.mpr low
        refine ⟨ha, ?_⟩
        intro w hw ne
        rcases List.mem_cons.mp hw with rfl | mem
        · by_cases eq : a = y
          · subst a; exact better
          exact lt_trans (h.2 y List.mem_cons_self (Ne.symm eq)) better
        exact h.2 w mem ne
      cases ys with
      | nil =>
        have eq := List.mem_singleton.mp rest
        subst a
        exact ⟨slope z y - 1, step _ (by simp [Wins]) (by grind)⟩
      | cons x xs =>
        obtain ⟨u, lo, hi⟩ := between (show slope y x < slope z y from (by
          rw [Convex] at cv; exact cv.1))
        by_cases eq : a = y
        · subst a
          exact ⟨u, step u (head_wins tail (tail_convex cv) lo) hi⟩
        obtain ⟨p, h⟩ := ih tail (tail_convex cv) rest
        refine ⟨p, step p h ?_⟩
        apply Classical.byContradiction
        intro bad
        have h₁ := head_wins tail (tail_convex cv) (p := p) (by grind)
        have h₂ := h₁.2 a rest eq
        have h₃ := h.2 y List.mem_cons_self (Ne.symm eq)
        grind

/-- Insert the next point at the high-rank end of a reversed stack. -/
def push [DecidableLT R] (z : Point R) : List (Point R) → List (Point R)
  | y :: x :: xs =>
    if slope y x < slope z y then z :: y :: x :: xs else push z (x :: xs)
  | xs => z :: xs

variable [DecidableLT R]

private def Below (p t : R) (l : List (Point R)) : Prop :=
  ∀ x ∈ l, t < value p x

omit [DecidableLT R] in
private theorem pop_below {z y x : Point R} {xs : List (Point R)} (zy : y.rank < z.rank)
    (yx : x.rank < y.rank) (bad : ¬ slope y x < slope z y) (p t : R) :
    Below p t (z :: x :: xs) ↔ Below p t (z :: y :: x :: xs) := by
  have left := compare zy p
  have right := compare yx p
  simp only [Below, List.mem_cons, forall_eq_or_imp]
  grind

private theorem push_spec (z : Point R) (l : List (Point R))
    (desc : Desc (z :: l)) (cv : Convex l) :
    (push z l).Sublist (z :: l) ∧ Convex (push z l) ∧
      (∀ p a, Wins p a (push z l) ↔ Wins p a (z :: l)) ∧
      (∀ p t, Below p t (push z l) ↔ Below p t (z :: l)) := by
  induction l with
  | nil => exact ⟨.refl _, trivial, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨.refl _, trivial, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    | cons x xs =>
      rw [push]
      split
      · rename_i h
        exact ⟨.refl _, by rw [Convex]; exact ⟨h, cv⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      · rename_i h
        have sub := (List.sublist_cons_self y (x :: xs)).cons_cons z
        obtain ⟨sub', shape, preserved, cutoff⟩ := ih (List.Pairwise.sublist sub desc) (tail_convex cv)
        obtain ⟨top, rest⟩ := List.pairwise_cons.mp desc
        have high := top y List.mem_cons_self
        have mid := (List.pairwise_cons.mp rest).1 x List.mem_cons_self
        exact ⟨sub'.trans sub, shape,
          fun p a => (preserved p a).trans (pop high mid h p a).symm,
          fun p t => (cutoff p t).trans (pop_below high mid h p t)⟩

/-- Fold the high-rank-first list from the right, inserting points in
increasing rank order just as in the stack implementation. -/
def hull : List (Point R) → List (Point R)
  | [] => []
  | z :: l => push z (hull l)

omit [DecidableLT R] in
private theorem win_cons {a z : Point R} {l : List (Point R)} {p : R} (fresh : z ∉ l) :
    Wins p a (z :: l) ↔
      (a = z ∧ Below p (value p a) l) ∨ (Wins p a l ∧ value p a < value p z) := by
  simp only [Wins, Below, List.mem_cons, forall_eq_or_imp]
  grind

private theorem hull_spec {l : List (Point R)} (desc : Desc l) :
    (hull l).Sublist l ∧ Convex (hull l) ∧
      (∀ p a, Wins p a (hull l) ↔ Wins p a l) ∧
      (∀ p t, Below p t (hull l) ↔ Below p t l) := by
  induction l with
  | nil => exact ⟨.refl _, trivial, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | cons z zs ih =>
    rw [hull]
    obtain ⟨high, tail⟩ := List.pairwise_cons.mp desc
    obtain ⟨sub, cv, win, below⟩ := ih tail
    have fresh : z ∉ zs := by intro mem; have := high z mem; grind
    have cut := sub.cons_cons z
    obtain ⟨sub', shape, w, b⟩ := push_spec z _ (List.Pairwise.sublist cut desc) cv
    refine ⟨sub'.trans cut, shape, ?_, ?_⟩
    · intro p a
      rw [w, win_cons (fun mem => fresh (sub.subset mem)), win_cons fresh, win, below]
    · intro p t
      rw [b]
      have h := below p t
      simp only [Below, List.mem_cons, forall_eq_or_imp] at h ⊢
      rw [h]

/-- Exact vertex selection, including omission of collinear interior
ranks. No assumption of strict slopes in the original profile. -/
theorem hull_iff {l : List (Point R)} (desc : Desc l) (a : Point R) :
    a ∈ hull l ↔ ∃ p, Wins p a l := by
  obtain ⟨sub, cv, win, _⟩ := hull_spec desc
  constructor
  · intro mem
    obtain ⟨p, h⟩ := exposed (List.Pairwise.sublist sub desc) cv mem
    exact ⟨p, (win p a).mp h⟩
  · rintro ⟨p, h⟩
    exact ((win p a).mpr h).1

end LatticeFiltration.NeuralAlgorithm
