import Std

/-!
CCXXVIII. Pruning comparisons over an arbitrary ordered field.

Use squared covolumes in the price test, avoiding logarithms. A deletion
is a sublist of an enumeration of the channels. The same set is listed
in enumeration order. The analytic input consists of Schur inequalities
and spectral expansions, not bounds on the approximation ratio.
-/

namespace LatticeFiltration.NeuralPruning
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {ι : Type}

/-- An eigenvalue and the squared size of the projection onto its eigenspace. -/
structure Mode (R : Type) where
  value : R
  mass : R

def Band (a b : R) (m : List (Mode R)) : Prop :=
  ∀ x ∈ m, 0 ≤ x.mass ∧ a ≤ x.value ∧ x.value ≤ b

def energy (m : List (Mode R)) : R := (m.map Mode.mass).sum
def forward (m : List (Mode R)) : R := (m.map fun x => x.value * x.mass).sum
def inverse (m : List (Mode R)) : R := (m.map fun x => x.mass / x.value).sum

private theorem mode_bounds {a b v w : R} (ha : 0 < a) (hw : 0 ≤ w)
    (lo : a ≤ v) (hi : v ≤ b) :
    0 ≤ w/v ∧ a * (w/v) ≤ w ∧ w ≤ b * (w/v) ∧
    a*b*(w/v) + v*w ≤ (a+b)*w := by
  have pv : 0 < v := by grind
  have cancel : w/v*v = w := Field.div_mul_cancel (by grind)
  have nn : 0 ≤ w/v := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pv).mp
    rw [cancel, Semiring.zero_mul]
    exact hw
  have l := OrderedRing.mul_le_mul_of_nonneg_right lo nn
  have u := OrderedRing.mul_le_mul_of_nonneg_right hi nn
  have d := OrderedRing.mul_nonneg (show 0 ≤ v-a by grind) (show 0 ≤ b-v by grind)
  refine ⟨nn, by grind, by grind, ?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pv).mp
  have hw' := OrderedRing.mul_nonneg d hw
  have eq : a*b*(w/v)*v = a*b*w := by rw [Semiring.mul_assoc, cancel]
  grind

/-- The inverse trace bounds and the chord bound come from the same
nonnegative spectral masses. No unit-diagonal hypothesis is needed here. -/
theorem spectral_bounds {a b : R} {m : List (Mode R)} (ha : 0 < a) (hm : Band a b m) :
    0 ≤ inverse m ∧ a * inverse m ≤ energy m ∧ energy m ≤ b * inverse m ∧
    a*b*inverse m + forward m ≤ (a+b)*energy m := by
  induction m with
  | nil => simp [inverse, energy, forward]; grind
  | cons x xs ih =>
    obtain ⟨hw, lo, hi⟩ := hm x (by simp)
    have one := mode_bounds ha hw lo hi
    have tail := ih (fun y hy => hm y (by simp [hy]))
    simp only [inverse, energy, forward, List.map_cons, List.sum_cons] at tail ⊢
    grind

/-- Unit coordinate vector in the spectral basis of a correlation matrix. -/
structure Coordinate (a b : R) where
  modes : List (Mode R)
  band : Band a b modes
  unit : energy modes = 1
  diagonal : forward modes = 1

theorem chord {a b : R} (ha : 0 < a) (v : Coordinate a b) :
    a*b*inverse v.modes ≤ a+b-1 := by
  have h := (spectral_bounds ha v.band).2.2.2
  rw [v.unit, v.diagonal] at h
  grind

theorem kantorovich {a b K : R} (ha : 0 < a) (hb : 1 ≤ b) (cap : b ≤ a*K) (v : Coordinate a b) :
    4*b*inverse v.modes ≤ a*(K+1)^2 := by
  have h := chord ha v
  have sq : 0 ≤ (a+b-2)^2 := OrderedRing.sq_nonneg
  have slack := OrderedRing.mul_nonneg (show 0 ≤ a*K-b by grind)
    (show 0 ≤ a*K+b+2*a by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ha).mp
  grind

/-- Weighted cardinality. -/
def total (s : ι → R) (S : List ι) : R := (S.map s).sum

theorem sum_compare (f g : ι → R) (u v : R) (S : List ι)
    (bound : ∀ i ∈ S, u*f i ≤ v*g i) : u*total f S ≤ v*total g S := by
  induction S with
  | nil => simp [total]; grind
  | cons i S ih =>
    have head := bound i (by simp)
    have tail := ih (fun j hj => bound j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at tail ⊢
    grind

/-- An arbitrary sorted refinement works, including all ways of breaking ties. -/
theorem prefix_min (f : ι → R) {Y X : List ι}
    (sorted : X.Pairwise (fun i j => f i ≤ f j)) (sub : Y.Sublist X) :
    total f (X.take Y.length) ≤ total f Y := by
  induction X generalizing Y with
  | nil =>
    have h := sub.length_le
    simp at h
    subst Y
    exact le_refl _
  | cons x X ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    cases Y with
    | nil => simp [total]
    | cons y Y =>
      have step : f x ≤ f y ∧ Y.Sublist X := by
        cases sub with
        | cons _ s => exact ⟨first y (s.subset (by simp)), (List.sublist_cons_self _ _).trans s⟩
        | cons_cons _ s => exact ⟨le_refl _, s⟩
      have tail := ih rest step.2
      simp only [List.length_cons, List.take_succ_cons, total, List.map_cons, List.sum_cons] at tail ⊢
      grind

/-- Multiplicative form of the two one-step tests at the edge price.
D is the squared volume. A is the earlier endpoint, i::B the later.
The marginal inequalities are the two regression comparisons obtained
by using respectively no predictors and all remaining predictors. -/
structure Endpoints (D : List ι → R) (i : ι) (s τ g : R) where
  A : List ι
  B : List ι
  before : 0 < D A
  after : 0 < D B
  add : τ * D A ≤ D (i :: A)
  remove : D (i :: B) ≤ τ * D B
  fullFit : s * D B ≤ D (i :: B)
  noFit : D (i :: A) ≤ g * D A

theorem price_bounds {D : List ι → R} {i : ι} {s τ g : R}
    (e : Endpoints D i s τ g) : s ≤ τ ∧ τ ≤ g :=
  ⟨(Field.IsOrdered.mul_le_mul_iff_of_pos_right e.after).mp (le_trans e.fullFit e.remove),
   (Field.IsOrdered.mul_le_mul_iff_of_pos_right e.before).mp (le_trans e.add e.noFit)⟩

/-- Hypotheses for a marked layer. Single coordinate spectra belong to Q.
The spectra for a deleted block belong to its principal precision block,
with masses summed over output rows. The trace formula is encoded by
'inverse'. The mass identity uses the unit output columns. -/
structure Layer (X : List ι) (a b : R) where
  pos : 0 < a
  low : a ≤ 1
  high : 1 ≤ b
  score : ι → R
  scale : ι → R
  volume : List ι → R
  nonneg : ∀ i ∈ X, 0 ≤ score i
  coord : ι → Coordinate a b
  edge : ∀ i ∈ X, Endpoints volume i (score i) (scale i) (score i * inverse (coord i).modes)
  block : List ι → List (Mode R)
  band : ∀ Y, Y.Sublist X → Band a b (block Y)
  mass : ∀ Y, Y.Sublist X → energy (block Y) = total score Y

namespace Layer
variable {X Y : List ι} {a b K : R} (M : Layer X a b)

def loss (S : List ι) : R := inverse (M.block S)

theorem trace_bounds (sub : Y.Sublist X) :
    0 ≤ M.loss Y ∧ a*M.loss Y ≤ total M.score Y ∧ total M.score Y ≤ b*M.loss Y := by
  have t := spectral_bounds M.pos (M.band Y sub)
  rw [M.mass Y sub] at t
  exact ⟨t.1, t.2.1, t.2.2.1⟩

theorem score_bounds (cap : b ≤ a*K) (i : ι) (hi : i ∈ X) :
    M.score i ≤ M.scale i ∧ a*M.scale i ≤ M.score i ∧
    4*b*M.scale i ≤ a*(K+1)^2*M.score i := by
  obtain ⟨l,u⟩ := price_bounds (M.edge i hi)
  have nn := M.nonneg i hi
  have hp := M.pos
  have hb := M.high
  have ha := M.low
  have k := OrderedRing.mul_le_mul_of_nonneg_right
    (kantorovich hp hb cap (M.coord i)) nn
  have c := OrderedRing.mul_le_mul_of_nonneg_right (chord hp (M.coord i)) nn
  have v := OrderedRing.mul_le_mul_of_nonneg_left u (show 0 ≤ 4*b by grind)
  have r := OrderedRing.mul_le_mul_of_nonneg_left u
    (OrderedRing.mul_nonneg (le_of_lt hp) (show 0 ≤ b by grind))
  have z := OrderedRing.mul_le_mul_of_nonneg_right ha nn
  refine ⟨l, ?_, by grind⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < b by grind)).mp
  grind

/-- The polygon scale sum gives independent estimates, and a tighter
coupled comparison with the actual loss of the same block. -/
theorem estimates (cap : b ≤ a*K) (sub : Y.Sublist X) :
    a * M.loss Y ≤ total M.scale Y ∧ total M.scale Y ≤ K * M.loss Y ∧
    4 * total M.scale Y ≤ a * (K+1)^2 * M.loss Y := by
  obtain ⟨nn, lo, hi⟩ := M.trace_bounds sub
  have p := M.pos
  have q := M.high
  have left := sum_compare M.score M.scale 1 1 Y (by
    intro i hi
    have := (M.score_bounds cap i (sub.subset hi)).1
    grind)
  have right := sum_compare M.scale M.score a 1 Y (by
    intro i hi
    have := (M.score_bounds cap i (sub.subset hi)).2.1
    grind)
  have sharp := sum_compare M.scale M.score (4*b) (a*(K+1)^2) Y
    (fun i hi => (M.score_bounds cap i (sub.subset hi)).2.2)
  have sq : 0 ≤ (K+1)^2 := OrderedRing.sq_nonneg
  have h := OrderedRing.mul_le_mul_of_nonneg_left hi (OrderedRing.mul_nonneg (le_of_lt p) sq)
  have d := OrderedRing.mul_le_mul_of_nonneg_right cap nn
  refine ⟨by grind, ?_, ?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < b by grind)).mp
    grind

/-- Theorem 1. Quantification over all sublists compares the prefix at
each budget directly with every competing deletion, including an optimum. -/
theorem all_budgets (cap : b ≤ a*K)
    (sorted : X.Pairwise (fun i j => M.scale i ≤ M.scale j)) (sub : Y.Sublist X) :
    let S := X.take Y.length
    total M.scale S ≤ K * M.loss Y ∧ M.loss S ≤ K * total M.scale S ∧
    4 * M.loss S ≤ (K+1)^2 * M.loss Y := by
  intro S
  have subS : S.Sublist X := List.take_sublist _ _
  have small := prefix_min M.scale sorted sub
  obtain ⟨first, _, _⟩ := M.estimates cap subS
  obtain ⟨_, second, sharp⟩ := M.estimates cap sub
  have hK : 0 ≤ K := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
    have := M.high
    grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left first hK
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (le_trans M.high cap)
    (M.trace_bounds subS).1
  refine ⟨le_trans small second, by grind, ?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
  have z : total M.scale S ≤ total M.scale Y := small
  grind

/-- Baseline. Only the trace bounds are used in this comparison. -/
theorem score_order (cap : b ≤ a*K)
    (sorted : X.Pairwise (fun i j => M.score i ≤ M.score j)) (sub : Y.Sublist X) :
    M.loss (X.take Y.length) ≤ K * M.loss Y := by
  have min := prefix_min M.score sorted sub
  have first := (M.trace_bounds (List.take_sublist Y.length X)).2.1
  obtain ⟨nn, _, last⟩ := M.trace_bounds sub
  have := OrderedRing.mul_le_mul_of_nonneg_right cap nn
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
  grind

/-- If the price picks an endpoint minimizing the upper proxy including
retention cost, compare with every alternative, even of different size. -/
theorem penalized {P : List ι → R} {S : List ι} (cap : b ≤ a*K)
    (s : S.Sublist X) (y : Y.Sublist X) (cost : 0 ≤ P Y)
    (optimal : total M.scale S + a*P S ≤ total M.scale Y + a*P Y) :
    4 * (M.loss S + P S) ≤ (K+1)^2 * (M.loss Y + P Y) := by
  have first := (M.estimates cap s).1
  have last := (M.estimates cap y).2.2
  have hK : 1 ≤ K := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
    have := M.low
    have := M.high
    grind
  have diff := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ K+3 by grind)
  have extra := OrderedRing.mul_nonneg diff (OrderedRing.mul_nonneg (le_of_lt M.pos) cost)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left M.pos).mp
  grind

end Layer
end LatticeFiltration.NeuralPruning
