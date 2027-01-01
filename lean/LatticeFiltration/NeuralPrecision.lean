import Std

/-!
Chapter CCXXVIII, Theorem 5. Index the channels in any fixed refinement
of the original coordinate flag. The data are its ordered slope labels
and a set cost satisfying the base and tightness inequalities. The proof
is independent of the construction of these data from log determinants.
Ranks run from zero to d, and only the first d entries of each row count.
-/

namespace LatticeFiltration.NeuralPrecision

open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev Mask := Nat → Bool

def initial (k : Nat) : Mask := fun i => decide (i < k)

def rank (A : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => if A n then rank A n + 1 else rank A n

def total (x : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total x n + x n

def mass (x : Nat → R) (A : Mask) : Nat → R
  | 0 => 0
  | n+1 => if A n then mass x A n + x n else mass x A n

theorem rank_le (A : Mask) (n : Nat) : rank A n ≤ n := by
  induction n with
  | zero => simp [rank]
  | succ n ih => rw [rank]; split <;> omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem initial_sums (x : Nat → R) (n k : Nat) :
    rank (initial k) n = min n k ∧ mass x (initial k) n = total x (min n k) := by
  induction n with
  | zero => simp [rank, mass, total]
  | succ n ih =>
    rw [rank, mass, ih.1, ih.2]
    by_cases h : n < k
    · rw [show initial k n = true by simp [initial, h],
        show min (n+1) k = n+1 by omega, show min n k = n by omega]
      simp [total]
    · rw [show initial k n = false by simp [initial, h],
        show min (n+1) k = min n k by omega]
      simp

theorem mass_nonneg (x : Nat → R) (A : Mask) (n : Nat)
    (hx : ∀ i, i < n → 0 ≤ x i) : 0 ≤ mass x A n := by
  induction n with
  | zero => rw [mass]; grind
  | succ n ih =>
    have prev := ih (fun i hi => hx i (by omega))
    have last := hx n (by omega)
    rw [mass]
    split <;> grind

/-- Weak increase of the slope labels, allowing ties inside a block. -/
def Sorted (d : Nat) (x : Nat → R) : Prop :=
  ∀ i j, i ≤ j → j < d → x i ≤ x j

/-- Filling from the left gives the cheapest sum at each rank. -/
theorem fill (x : Nat → R) (A : Mask) (d : Nat) (hx : Sorted d x) :
    total x (rank A d) ≤ mass x A d := by
  induction d with
  | zero => rw [rank, mass, total]; grind
  | succ d ih =>
    have prev := ih (fun i j hij hj => hx i j hij (by omega))
    have next := hx (rank A d) d (rank_le A d) (by omega)
    rw [rank, mass]
    cases h : A d <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact prev
    · rw [total]; grind

def Vertex (d : Nat) (x : Nat → R) (k : Nat) : Prop :=
  k = 0 ∨ k = d ∨ ∃ i, k = i+1 ∧ k < d ∧ x i < x k

/-- A base together with its tight flag. -/
structure Flag (d : Nat) (C : Mask → R) (x : Nat → R) : Prop where
  sorted : Sorted d x
  base : ∀ A, mass x A d ≤ C A
  tight : ∀ k, Vertex d x k → C (initial k) = total x k

/-- Convexity at the integer ranks. The polygon interpolates linearly. -/
def Convex (d : Nat) (P : Nat → R) : Prop :=
  ∀ i, i+1 < d → P (i+1) - P i ≤ P (i+2) - P (i+1)

def Below (d : Nat) (C : Mask → R) (P : Nat → R) : Prop :=
  ∀ A, P (rank A d) ≤ C A

/-- If a convex competitor crosses an edge from below, it stays strictly
above it to the next vertex. This contradicts the vertex bounds. -/
private theorem no_crossing {d : Nat} {x P : Nat → R}
    (conv : Convex d P) (atVertex : ∀ k, Vertex d x k → P k ≤ total x k)
    (i : Nat) (hi : i < d) (above : total x (i+1) < P (i+1))
    (rise : x i < P (i+1) - P i) : False := by
  have inside : i+1 < d := by
    by_cases h : i+1 = d
    · have := atVertex _ (.inr (.inl h))
      grind
    · omega
  by_cases h : x i < x (i+1)
  · have := atVertex (i+1) (.inr (.inr ⟨i, rfl, inside, h⟩))
    grind
  · have := conv i inside
    exact no_crossing conv atVertex (i+1) inside
      (by rw [total]; grind) (by grind)
termination_by d-i

theorem on_edges {d : Nat} {x P : Nat → R} (conv : Convex d P)
    (atVertex : ∀ k, Vertex d x k → P k ≤ total x k) :
    ∀ k, k ≤ d → P k ≤ total x k := by
  intro k hk
  induction k with
  | zero => exact atVertex 0 (.inl rfl)
  | succ i ih =>
    have prev := ih (by omega)
    by_cases h : total x (i+1) < P (i+1)
    · exact False.elim (no_crossing conv atVertex i hk h (by rw [total] at h; grind))
    · grind

theorem Flag.minorant {d : Nat} {C : Mask → R} {x : Nat → R} (f : Flag d C x) :
    Convex d (total x) ∧ Below d C (total x) := by
  constructor
  · intro i hi
    have := f.sorted i (i+1) (by omega) hi
    simp only [total]
    grind
  · intro A
    have := fill x A d f.sorted
    have := f.base A
    grind

variable [DecidableLE R]

def clip (x : Nat → R) (t : R) (i : Nat) : R := if x i ≤ t then x i else t

def spend (x : Nat → R) (t : R) (i : Nat) : R := x i - clip x t i

def scale (d : Nat) (C : Mask → R) (b : Nat → R) (A : Mask) : R :=
  C A - mass b A d

theorem spend_nonneg (x : Nat → R) (t : R) (i : Nat) : 0 ≤ spend x t i := by
  unfold spend clip
  split <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem none_active (x : Nat → R) (t : R) (n : Nat)
    (low : ∀ i, i < n → x i ≤ t) : total (spend x t) n = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have e : spend x t i = 0 := by
      simp only [spend, clip, low i (by omega), ite_true]
      grind
    rw [total, e, ih (fun j hj => low j (by omega))]
    grind

/-- In the active suffix the spend is affine, u - v*t. If its
solution crosses the preceding label, absorb that label and recurse. -/
private theorem solve_tail {x : Nat → R} {n : Nat}
    (sorted : Sorted n x) (B u v : R) (pos : 0 < v) :
    ∃ t, total (spend x t) n + u - v*t = B := by
  induction n generalizing u v with
  | zero =>
    have e : (u-B)/v*v = u-B := Field.div_mul_cancel (by grind)
    exact ⟨(u-B)/v, by rw [total]; grind⟩
  | succ i ih =>
    have e : (u-B)/v*v = u-B := Field.div_mul_cancel (by grind)
    by_cases h : x i ≤ (u-B)/v
    · refine ⟨(u-B)/v, ?_⟩
      rw [none_active _ _ _ (by
        intro j hj
        have := sorted j i (by omega) (by omega)
        grind)]
      grind
    · obtain ⟨t, eq⟩ := ih (fun j k hjk hk => sorted j k hjk (by omega))
        (u+x i) (v+1) (by grind)
      have active : t < x i := by
        by_cases hit : x i ≤ t
        · rw [none_active _ _ _ (by
            intro j hj
            have := sorted j i (by omega) (by omega)
            grind)] at eq
          have step := (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mpr hit
          have := (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
            (show x i * v ≤ (u-B)/v*v by grind)
          grind
        · grind
      refine ⟨t, ?_⟩
      have last : spend x t i = x i - t := by unfold spend clip; split <;> grind
      rw [total, last]
      grind

/-- A threshold exists for every nonnegative budget in positive dimension.
The construction needs no continuity or completeness assumption. -/
theorem threshold_exists {d : Nat} {x : Nat → R}
    (sorted : Sorted d x) (size : 0 < d) {B : R} (budget : 0 ≤ B) :
    ∃ t, total (spend x t) d = B := by
  cases d with
  | zero => omega
  | succ i =>
    obtain ⟨t, eq⟩ := solve_tail (x := x) (n := i)
      (fun j k hjk hk => sorted j k hjk (by omega)) B (x i) 1 (by grind)
    refine ⟨t, ?_⟩
    rw [total]
    by_cases hit : x i ≤ t
    · rw [none_active _ _ _ (by
        intro j hj
        have := sorted j i (by omega) (by omega)
        grind)] at eq ⊢
      have last : spend x t i = 0 := by simp only [spend, clip, hit, ite_true]; grind
      rw [last]
      grind
    · have last : spend x t i = x i - t := by unfold spend clip; split <;> grind
      rw [last]
      grind

/-- Increasing the budget never decreases any precision, even if the
threshold for zero budget was chosen differently. -/
theorem spend_monotone {d : Nat} {x : Nat → R} {s t : R}
    (budgets : total (spend x s) d ≤ total (spend x t) d) :
    ∀ i, i < d → spend x s i ≤ spend x t i := by
  have anti : ∀ a b, a ≤ b → ∀ i, spend x b i ≤ spend x a i := by
    intro a b h i
    unfold spend clip
    split <;> split <;> grind
  by_cases order : t ≤ s
  · exact fun i _ => anti t s order i
  have rev := anti s t (by grind)
  have prev : ∀ n, total (spend x t) n ≤ total (spend x s) n := by
    intro n
    induction n with
    | zero => rw [total, total]; grind
    | succ i ih =>
      have := rev i
      simp only [total]
      grind
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    have := rev d
    have := prev d
    simp only [total] at budgets
    intro i hi
    by_cases h : i = d
    · subst i; grind
    · exact ih (by grind) i (by omega)

theorem mass_clip (x : Nat → R) (t : R) (A : Mask) (d : Nat) :
    mass (clip x t) A d = mass x A d - mass (spend x t) A d := by
  induction d with
  | zero => simp only [mass]; grind
  | succ d ih =>
    simp only [mass, ih]
    have : spend x t d = x d - clip x t d := rfl
    cases A d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem total_clip (x : Nat → R) (t : R) (d : Nat) :
    total (clip x t) d = total x d - total (spend x t) d := by
  have h := mass_clip x t (initial d) d
  rwa [(initial_sums _ _ _).2, (initial_sums _ _ _).2,
    (initial_sums _ _ _).2, Nat.min_self] at h

theorem clip_vertex {d : Nat} {x : Nat → R} {k : Nat} {t : R}
    (h : Vertex d (clip x t) k) : Vertex d x k := by
  rcases h with h | h | ⟨i, e, hi, jump⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨i, e, hi, ?_⟩)
    unfold clip at jump
    split at jump <;> split at jump <;> grind

/-- The selected allocation produces precisely the capped slopes. -/
theorem Flag.scaled {d : Nat} {C : Mask → R} {x : Nat → R}
    (f : Flag d C x) (t : R) :
    Flag d (scale d C (spend x t)) (clip x t) := by
  constructor
  · intro i j hij hj
    have := f.sorted i j hij hj
    unfold clip
    split <;> split <;> grind
  · intro A
    rw [mass_clip, scale]
    have := f.base A
    grind
  · intro k hk
    have h := clip_vertex hk
    have kd : k ≤ d := by
      rcases h with h | h | ⟨i, e, hi, _⟩ <;> omega
    rw [scale, f.tight k h, (initial_sums _ _ _).2,
      show min d k = k by omega, total_clip]

private theorem before_cap {d : Nat} {x : Nat → R} {k : Nat} {t : R}
    (sorted : Sorted d x) (h : Vertex d (clip x t) k) (ne : k ≠ d) :
    total (spend x t) k = 0 := by
  apply none_active
  intro i hi
  rcases h with hk | hk | ⟨j, e, hj, jump⟩
  · omega
  · omega
  · have hle := sorted i j (by omega) (by omega)
    unfold clip at jump
    split at jump <;> split at jump <;> grind

/-- At every remaining corner the capped prefix is unchanged, except
at d where all allocations must spend the same total. -/
theorem Flag.vertex_bound {d : Nat} {C : Mask → R} {x b : Nat → R} {t : R}
    (f : Flag d C x) (pos : ∀ i, i < d → 0 ≤ b i)
    (budget : total b d = total (spend x t) d)
    (k : Nat) (hk : Vertex d (clip x t) k) :
    scale d C b (initial k) ≤ total (clip x t) k := by
  have v := clip_vertex hk
  have paid := mass_nonneg b (initial k) d pos
  rw [scale, f.tight k v, total_clip]
  by_cases e : k = d
  · subst k
    rw [(initial_sums _ _ _).2, Nat.min_self, budget]
    grind
  · rw [before_cap f.sorted hk e]
    grind

/-- Theorem 5 at all integer ranks, including zero and the full rank.
The threshold determines the budget. The clipped sum itself is an
admissible convex lower bound and dominates every convex lower bound
for every feasible allocation, including the selected one. -/
theorem optimal_polygon {d : Nat} {C : Mask → R} {x : Nat → R}
    (f : Flag d C x) (t : R) :
    Convex d (total (clip x t)) ∧
    Below d (scale d C (spend x t)) (total (clip x t)) ∧
    ∀ b : Nat → R, (∀ i, i < d → 0 ≤ b i) →
      total b d = total (spend x t) d →
      ∀ P, Convex d P → Below d (scale d C b) P →
      ∀ k, k ≤ d → P k ≤ total (clip x t) k := by
  have ⟨conv, low⟩ := (f.scaled t).minorant
  refine ⟨conv, low, ?_⟩
  intro b pos budget P cv bd
  apply on_edges cv
  intro k hk
  have kd : k ≤ d := by
    rcases hk with h | h | ⟨i, e, hi, _⟩ <;> omega
  have bound := bd (initial k)
  rw [(initial_sums x _ _).1, show min d k = k by omega] at bound
  have cap := f.vertex_bound pos budget k hk
  grind

/-- Transfer to full sections X. A fixed mask per section encodes its
successive image ranks by selecting that many positions per block.
The sum of projected costs before scaling is graded. Supply its lower
bound from semistability, and the projection inequality after uniform
scaling on blocks. Only coordinate inclusion is needed for rivals. -/
theorem full_polygon {X : Type} {d : Nat} {C : Mask → R} {x : Nat → R}
    (f : Flag d C x) (t : R) (cost : (Nat → R) → X → R)
    (parts : X → Mask) (graded : X → R)
    (coordinates : ∀ b A, ∃ U, rank (parts U) d = rank A d ∧ cost b U = scale d C b A)
    (semistable : ∀ U, mass x (parts U) d ≤ graded U)
    (project : ∀ U, graded U - mass (spend x t) (parts U) d ≤ cost (spend x t) U) :
    Convex d (total (clip x t)) ∧
    (∀ U, total (clip x t) (rank (parts U) d) ≤ cost (spend x t) U) ∧
    ∀ b : Nat → R, (∀ i, i < d → 0 ≤ b i) →
      total b d = total (spend x t) d →
      ∀ P, Convex d P → (∀ U, P (rank (parts U) d) ≤ cost b U) →
      ∀ k, k ≤ d → P k ≤ total (clip x t) k := by
  have ⟨cv, _, dom⟩ := optimal_polygon f t
  refine ⟨cv, ?_, ?_⟩
  · intro U
    have low := fill (clip x t) (parts U) d (f.scaled t).sorted
    rw [mass_clip] at low
    have := semistable U
    have := project U
    grind
  · intro b pos budget P conv below
    apply dom b pos budget P conv
    intro A
    obtain ⟨U, r, value⟩ := coordinates b A
    have h := below U
    rwa [r, value] at h

/-! Precision bounds. A convex penalty is specified through supporting
lines. This keeps the analytic facts about the exponential separate
from the finite summation argument. -/

def Supports (φ m : R → R) : Prop :=
  ∀ a z, φ a + m a * (z-a) ≤ φ z

omit [DecidableLE R] in
private theorem slopes_mono {φ m : R → R} (h : Supports φ m)
    {a b : R} (lt : a < b) : m a ≤ m b := by
  have ab := h a b
  have ba := h b a
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < b-a by grind)).mp
  grind

omit [DecidableLE R] in
/-- Summation by parts needs a prefix comparison only at jumps of c.
The competing row y need not be sorted. -/
theorem convex_sum {d : Nat} {c y : Nat → R} {φ m : R → R}
    (support : Supports φ m) (sorted : Sorted d c)
    (atVertex : ∀ k, Vertex d c k → total y k ≤ total c k)
    (endpoint : total y d = total c d) :
    total (fun i => φ (c i)) d ≤ total (fun i => φ (y i)) d := by
  have aux : ∀ n, n ≤ d → total (fun i => φ (c i)) n +
      m (c (n-1)) * (total y n - total c n) ≤ total (fun i => φ (y i)) n := by
    intro n hn
    induction n with
    | zero => simp only [total]; grind
    | succ i ih =>
      have prev := ih (by omega)
      have bend : m (c i) * (total y i - total c i) ≤
          m (c (i-1)) * (total y i - total c i) := by
        cases i with
        | zero => grind
        | succ j =>
          rw [Nat.add_sub_cancel]
          have inc := sorted j (j+1) (by omega) hn
          by_cases h : c j = c (j+1)
          · rw [h]; grind
          · have lt : c j < c (j+1) := by grind
            have hi := atVertex (j+1) (.inr (.inr ⟨j, rfl, hn, lt⟩))
            have step := slopes_mono support lt
            have := OrderedRing.mul_nonneg (show 0 ≤ m (c (j+1)) - m (c j) by grind)
              (show 0 ≤ total c (j+1) - total y (j+1) by grind)
            grind
      have last := support (c i) (y i)
      simp only [total, Nat.add_sub_cancel]
      grind
  have h := aux d (Nat.le_refl d)
  rw [endpoint] at h
  grind

omit [DecidableLE R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_sub (x b : Nat → R) (n : Nat) :
    total (fun i => x i - b i) n = total x n - total b n := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

/-- The lower half of the precision corollary. Keep the log pivots y of
any order indexed by the original channels. Only the original vertex
prefix inequalities and equality of totals are needed. -/
theorem precision_lower {d : Nat} {C : Mask → R} {x y b : Nat → R} {t : R}
    {φ m : R → R} (f : Flag d C x) (support : Supports φ m)
    (pivots : ∀ k, Vertex d x k → total y k ≤ C (initial k))
    (endpoint : total y d = total x d)
    (pos : ∀ i, i < d → 0 ≤ b i) (budget : total b d = total (spend x t) d) :
    total (fun i => φ (clip x t i)) d ≤ total (fun i => φ (y i - b i)) d := by
  apply convex_sum (y := fun i => y i - b i) support (f.scaled t).sorted
  · intro k hk
    have kd : k ≤ d := by
      rcases hk with h | h | ⟨i, e, hi, _⟩ <;> omega
    have upper := f.vertex_bound pos budget k hk
    rw [scale, (initial_sums _ _ _).2, show min d k = k by omega] at upper
    have lower := pivots k (clip_vertex hk)
    rw [total_sub]
    grind
  · rw [total_sub, endpoint, budget, total_clip]

omit [DecidableLE R] in
/-- At each point of a symmetric interval, use a support through
that point and compare it with both endpoints to obtain the chord. -/
private theorem chord {φ m : R → R} (support : Supports φ m)
    (c z L K : R) (lo : -L ≤ z) (hi : z ≤ L)
    (ends : φ (c-L) + φ (c+L) ≤ 2*K*φ c) :
    2*L*φ (c+z) ≤ 2*L*K*φ c + (φ (c+L) - φ (c-L))*z := by
  have minus := support (c+z) (c-L)
  have plus := support (c+z) (c+L)
  have left := OrderedRing.mul_nonneg (show 0 ≤ L-z by grind)
    (show 0 ≤ φ (c-L) - (φ (c+z) + m (c+z) * ((c-L) - (c+z))) by grind)
  have right := OrderedRing.mul_nonneg (show 0 ≤ L+z by grind)
    (show 0 ≤ φ (c+L) - (φ (c+z) + m (c+z) * ((c+L) - (c+z))) by grind)
  have bound := OrderedRing.mul_nonneg (show 0 ≤ L by grind)
    (show 0 ≤ 2*K*φ c - (φ (c-L) + φ (c+L)) by grind)
  grind

omit [DecidableLE R] in
/-- Each block has zero total deviation. Multiplying by any function
constant on each block preserves cancellation. -/
theorem cancel_blocks {d : Nat} {x y : Nat → R}
    (sorted : Sorted d x) (tight : ∀ k, Vertex d x k → total y k = total x k)
    (w : R → R) :
    total (fun i => w (x i) * (y i - x i)) d = 0 := by
  have aux : ∀ n, n ≤ d → total (fun i => w (x i) * (y i - x i)) n =
      w (x (n-1)) * (total y n - total x n) := by
    intro n hn
    induction n with
    | zero => simp only [total]; grind
    | succ i ih =>
      have prev := ih (by omega)
      have bend : w (x i) * (total y i - total x i) =
          w (x (i-1)) * (total y i - total x i) := by
        cases i with
        | zero => rfl
        | succ j =>
          rw [Nat.add_sub_cancel]
          have inc := sorted j (j+1) (by omega) hn
          by_cases h : x j = x (j+1)
          · rw [h]
          · rw [tight (j+1) (.inr (.inr ⟨j, rfl, hn, by grind⟩))]
            grind
      simp only [total, Nat.add_sub_cancel]
      grind
  rw [aux d (Nat.le_refl d), tight d (.inr (.inl rfl))]
  grind

omit [DecidableLE R] in
private theorem sum_bound {J K w : Nat → R} (n : Nat) (a b : R)
    (h : ∀ i, i < n → a * J i ≤ b * K i + w i) :
    a * total J n ≤ b * total K n + total w n := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have step := h n (by omega)
    simp only [total]
    grind

/-- Upper precision bound for a refinement with log pivots y.
For the exponential penalty take L = log(h)/2, K = (h + 1/h)/2.
The symmetric endpoint identity is the only extra analytic input. -/
theorem precision_upper {d : Nat} {x y : Nat → R}
    {φ m : R → R} (sorted : Sorted d x) (support : Supports φ m)
    (tight : ∀ k, Vertex d x k → total y k = total x k)
    (t L K : R) (radius : 0 ≤ L)
    (pivots : ∀ i, i < d → -L ≤ y i - x i ∧ y i - x i ≤ L)
    (ends : ∀ c, φ (c-L) + φ (c+L) ≤ 2*K*φ c) :
    total (fun i => φ (y i - spend x t i)) d ≤ K * total (fun i => φ (clip x t i)) d := by
  by_cases zero : L = 0
  · subst L
    clear sorted tight radius
    induction d with
    | zero => simp only [total]; grind
    | succ d ih =>
      have prev := ih (fun i hi => pivots i (by omega))
      have ⟨lo, hi⟩ := pivots d (by omega)
      have e : y d - spend x t d = clip x t d := by unfold spend; grind
      have bound := ends (clip x t d)
      rw [show clip x t d - 0 = clip x t d by grind, Semiring.add_zero] at bound
      simp only [total, e]
      grind
  let w := fun a => φ ((if a ≤ t then a else t)+L) - φ ((if a ≤ t then a else t)-L)
  have bound := sum_bound
    (J := fun i => φ (y i - spend x t i))
    (K := fun i => φ (clip x t i))
    (w := fun i => w (x i) * (y i - x i))
    d (2*L) (2*L*K) (by
      intro i hi
      have ⟨lo, up⟩ := pivots i hi
      have e : y i - spend x t i = clip x t i + (y i - x i) := by
        unfold spend; grind
      rw [e]
      exact chord support _ _ _ _ lo up (ends _))
  rw [cancel_blocks sorted tight w] at bound
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 2*L by grind)).mp
  grind

end LatticeFiltration.NeuralPrecision
