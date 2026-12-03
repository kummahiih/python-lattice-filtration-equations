import Std.Tactic
import GraphAlgebra

/-! XXX: score-cut reconstruction, with integer scores (rational scores
can be scaled by a positive common denominator). The geometric
degree inequality, existence of a maximizer and metric quotient
properties are premises, not consequences of graph syntax. -/
namespace SlopeProof

theorem vanishing_contradiction (t a b c d : Int)
    (h1 : t ≤ a) (h2 : a ≤ b+c) (h3 : b ≤ d)
    (h4 : d+c < t) : False := by omega

theorem optimal_pair (a b m j h : Int)
    (ha : a=h) (hb : b=h) (hm : m≤h) (hj : j≤h)
    (hs : a+b≤m+j) : m=h ∧ j=h := by omega

/-- All maximizers are below a maximal-rank optimizer, assuming
join closure and strict rank growth on strict inclusions. -/
theorem greatest_optimizer {X : Type} (le : X → X → Prop)
    (join : X → X → X) (rank score : X → Int) (f : X)
    (hmax : ∀ a, score a ≤ score f)
    (hjoin : ∀ a b, score a + score b ≤ score (join a b) + score f)
    (hrank : ∀ a, score a = score f → rank a ≤ rank f)
    (hleft : ∀ a b, le a (join a b))
    (hright : ∀ a b, le b (join a b))
    (hstrict : ∀ a b, le a b → rank b ≤ rank a → a=b) :
    ∀ a, score a=score f → le a f := by
  intro a ha
  have hj := hjoin a f
  have h := hmax (join a f)
  have he : score (join a f)=score f := by omega
  have hr := hrank (join a f) he
  have eq := hstrict f (join a f) (hright a f) hr
  rw [eq]
  exact hleft a f

/-- Cross-threshold optimality rules out any positive rank gap. -/
theorem nested_gap (a b m j t u k : Int)
    (ht : u<t) (hk : 0≤k) (ha : m≤a) (hb : j≤b)
    (hc : a+b+(t-u)*k≤m+j) : k=0 := by
  by_cases hn : k=0
  · exact hn
  · have hp : 0<k := by omega
    have hd : 0<t-u := by omega
    have hprod := Int.mul_pos hd hp
    omega

theorem split_bound (w a m j : Int)
    (hs : w+a≤m+j) : w≤m+(j-a) := by omega

/-- The order cut itself: every high object below every low object.
An object in both is uniquely determined under antisymmetry. -/
theorem cut_unique {X : Type} (le : X → X → Prop)
    (high low : X → Prop) (f g : X)
    (cross : ∀ a b, high a → low b → le a b)
    (anti : ∀ a b, le a b → le b a → a=b)
    (hf : high f ∧ low f) (hg : high g ∧ low g) : f=g :=
  anti f g (cross f g hf.1 hg.2) (cross g f hg.1 hf.2)

/-- A graph rectangle has no forbidden connection precisely when
all pairs satisfy the supplied relation. The edge model excludes I
endpoints by restricting to ordinary atoms. -/
theorem rectangle_edges {X : Type} (h l : X → Prop) (a b : X) :
    (GraphAlgebra.mul
       (GraphAlgebra.C (fun p => ∃ x, p = .atom x ∧ h x))
       (GraphAlgebra.C (fun p => ∃ x, p = .atom x ∧ l x))).graph.edges
       (.atom a) (.atom b) ↔ h a ∧ l b := by
  simp [GraphAlgebra.mul, GraphAlgebra.C, GraphAlgebra.ordinary,
    GraphAlgebra.Graph.mul, GraphAlgebra.emptyEdges]

theorem rectangle_cap {X : Type} (h l : X → Prop) (e : X → X → Prop) :
    (∀ a b, ¬ ((h a ∧ l b) ∧ ¬ e a b)) ↔
    (∀ b, l b → ∀ a, h a → e a b) := by
  classical
  constructor
  · intro hn b hb a ha
    by_cases he : e a b
    · exact he
    · exact False.elim (hn a b ⟨⟨ha,hb⟩,he⟩)
  · intro he a b hn
    exact hn.2 (he b hn.1.2 a hn.1.1)

/-- Lemma 10.10(a), conditional integer degree ledger. The image
bound, index bound and both additivity equations are explicit inputs. -/
theorem degree_parallelogram (w v k y p image q : Int)
    (source_add : w = k + p) (target_add : y = v + q)
    (projection_bound : p ≤ image) (saturation_bound : image ≤ q) :
    w + v ≤ k + y := by omega

/-- Lemma 10.10(b), conditional degree ledger after the index step. -/
theorem degree_line_lower_bound (line cyclic index_loss : Int)
    (finite_index : line = cyclic + index_loss) (nonneg : 0 ≤ index_loss) :
    cyclic ≤ line := by omega

/-- Division-free degree Additivity ledger in rank two; the Schur
complement equation is supplied in exact, cleared variables. -/
theorem schur_rank_two_int (a b d q det : Int)
    (hdet : det = a*d - b*b) (hschur : a*q = a*d - b*b) :
    det = a*q ∧ a*d = b*b + a*q := by omega

/-- Images followed by Index, after clearing denominators in the
degree/mean-log bound and supplying the nonnegative index loss. -/
theorem image_index_budget (source image saturation budget loss : Int)
    (image_bound : source ≤ image + budget)
    (index_formula : image = saturation - loss)
    (index_nonneg : 0 ≤ loss) :
    source + loss ≤ saturation + budget ∧ source ≤ saturation + budget := by omega

/-- Corpus A: compose Images and Index with supplied extrema.
All numbers share an exact integer scale; no metric premise
is inferred by the ledger. -/
theorem minimum_image_budget (minimum quotient image saturation maximum shift loss : Int)
    (source : minimum ≤ quotient) (images : quotient ≤ image + shift)
    (index_formula : image = saturation - loss) (index_nonneg : 0 ≤ loss)
    (target : saturation ≤ maximum) : minimum + loss ≤ maximum + shift := by
  have ledger := image_index_budget quotient image saturation shift loss
    images index_formula index_nonneg
  have tight := ledger.1
  omega

/-- Structural intersection ledger from Proposition 11.8. The local
contraction, same-rank index identity and additivity must already
be supplied in the same integer degree scale. -/
theorem intersection_degree_budget (f kernel quotient image target loss : Int)
    (additivity : f = kernel + quotient)
    (contracting : quotient ≤ image)
    (index_formula : image = target - loss)
    (index_nonneg : 0 ≤ loss) : f + loss ≤ kernel + target := by
  have bound : quotient ≤ image + 0 := by omega
  have step := (image_index_budget quotient image target 0 loss
    bound index_formula index_nonneg).1
  omega

/-- Vanishing of a pairing on a larger set implies its vanishing
on a smaller set. No bidual or metric assumption is encoded. -/
theorem annihilator_antitone {X Y : Type}
    (zero : X → Y → Prop) (s t : X → Prop)
    (h : ∀ x, s x → t x) (y : Y) (ann : ∀ x, t x → zero x y) :
    ∀ x, s x → zero x y :=
  fun x hx => ann x (h x hx)

/-- Negation turns an attained integer minimum into an attained maximum. -/
theorem neg_min_is_max {X : Type} (score : X → Int) (m : Int)
    (lower : ∀ x, m ≤ score x) (attains : ∃ x, score x = m) :
    (∀ x, -score x ≤ -m) ∧ (∃ x, -score x = -m) := by
  constructor
  · intro x
    have := lower x
    omega
  · obtain ⟨x, h⟩ := attains
    exact ⟨x, by rw [h]⟩

/-- The exterior slope law with the denominators cleared, after
supplying the incidence and determinant multiplicity equations. -/
theorem exterior_slope_cross (r b g s d dw : Int)
    (count : r*b = g*s) (degree : dw = b*d) :
    r*dw = (g*s)*d := by
  rw [degree, ← Int.mul_assoc, count]

/-- Successive place scaling adds the degree losses once the log
increments have been supplied in common units. -/
theorem scaling_losses_compose (d r u v : Int) :
    (d-r*u)-r*v = d-r*(u+v) := by
  rw [Int.mul_add]
  omega

/-- Encode an integer in the interval [-b,b] by its nonnegative offset.
No geometric assertion that such a bound exists is used here. -/
def boundedCoordinate (b : Nat) (x : Int)
    (lo : -(b : Int) ≤ x) (hi : x ≤ (b : Int)) : Fin (2*b+1) :=
  ⟨(x + (b : Int)).toNat, by omega⟩

theorem boundedCoordinate_injective (b : Nat) (x y : Int)
    (xlo : -(b : Int) ≤ x) (xhi : x ≤ (b : Int))
    (ylo : -(b : Int) ≤ y) (yhi : y ≤ (b : Int))
    (h : boundedCoordinate b x xlo xhi = boundedCoordinate b y ylo yhi) :
    x = y := by
  have offset := congrArg Fin.val h
  change (x + (b : Int)).toNat = (y + (b : Int)).toNat at offset
  omega

/-- Euclidean opening bridge: the two equal finite-index corrections
cancel when the genuine metric quotients have been compared. This
does not construct the two saturations, isomorphism or metrics. -/
theorem equal_index_determinant_bridge
    (w x j k j0 x0 source target indexLoss : Int)
    (wAdd : w = j0 + source) (kAdd : k = x0 + target)
    (jIndex : j = j0 - indexLoss) (xIndex : x = x0 - indexLoss)
    (contracting : source ≤ target) : w + x ≤ j + k := by
  omega

/-- The arithmetic at a proper corner, given the upper bounds. -/
theorem strict_corner_of_upper_bound (w p left right uLeft uRight : Int)
    (degree_le : w ≤ p) (left_le : left ≤ uLeft) (right_le : right ≤ uRight)
    (strict : uLeft + uRight < 2*w) : left + right < 2*p := by
  omega

/-- Exclude a distinct same-rank stage once the degree and concavity
bounds are supplied. This is not a metric or canonical-polygon theorem. -/
theorem strict_corner_excludes_competitor (w stage inner outer diamond cap : Int)
    (maximizes : w ≤ stage) (parallelogram : w + stage ≤ diamond)
    (bounds : diamond ≤ outer) (concavity : outer ≤ inner)
    (majorizes : inner ≤ cap) (strict : cap < 2*w) : False := by
  omega

/-- The gap survives vertical one-sided error. Neither the finite
envelope nor existence of a candidate attaining its corner is assumed
to be formalized locally. -/
theorem corner_survives_error (p q left right qLeft qRight η : Int)
    (error : p ≤ q + η) (left_le : qLeft ≤ left) (right_le : qRight ≤ right)
    (gap : left + right + 2*η < 2*p) :
    left + right < 2*q ∧ qLeft + qRight < 2*q := by
  constructor <;> omega

/-- At a recovered corner a supplied distinct-competitor ledger contradicts
the strict gap. The attaining degree, polygon bounds and geometric
competitor budget are premises, not verified by this theorem. -/
theorem recovered_corner_excludes_competitor
    (p q left right qLeft qRight η stage diamond outer : Int)
    (error : p ≤ q + η) (left_le : qLeft ≤ left) (right_le : qRight ≤ right)
    (gap : left + right + 2*η < 2*p)
    (attaining_le_stage : q ≤ stage) (parallelogram : q + stage ≤ diamond)
    (bounds : diamond ≤ outer) (concavity : outer ≤ left + right) : False := by
  have strict := (corner_survives_error p q left right qLeft qRight η
    error left_le right_le gap).1
  exact strict_corner_excludes_competitor q stage (left + right) outer
    diamond (left + right) attaining_le_stage parallelogram bounds concavity
    (by omega) strict

/-- Twice a lowered corner can be chosen as the maximum of the
neighbor sum and twice an upper bound for the candidate values. The
doubled units allow the midpoint without requiring integer division. -/
theorem lower_unattained_corner (q neighbors bound : Int)
    (corner : neighbors < 2*q) (unattained : bound < q) :
    ∃ loweredTwice : Int, neighbors ≤ loweredTwice ∧
      2*bound ≤ loweredTwice ∧ loweredTwice < 2*q := by
  by_cases h : neighbors ≤ 2*bound
  · exact ⟨2*bound, h, by omega, by omega⟩
  · exact ⟨neighbors, by omega, by omega, corner⟩

/-- The nonzero-map ledger at a weak target cutoff. All supplied
metric/order inequalities must then be tight, including the index loss.
Integer scores are an abstract arithmetic slice, not lattice slopes. -/
theorem vanishing_boundary_tight
    (t quotient image saturated maxTarget normCap c indexLoss : Int)
    (source : t ≤ quotient) (images : quotient ≤ image + normCap)
    (index : saturated = image + indexLoss) (loss : 0 ≤ indexLoss)
    (target : saturated ≤ maxTarget) (bound : normCap ≤ c)
    (weak : maxTarget ≤ t - c) :
    quotient = t ∧ image = t - c ∧ saturated = image ∧
      maxTarget = t - c ∧ normCap = c ∧ indexLoss = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The order part of the maximal-rank tie rule, after score
maximality and strict rank growth have been supplied. -/
theorem maximal_rank_score_strict (scoreF scoreU rankF rankU : Int)
    (maximizes : scoreU ≤ scoreF)
    (ties : scoreU = scoreF → rankU ≤ rankF)
    (grows : rankF < rankU) : scoreU < scoreF := by
  by_cases same : scoreU = scoreF
  · have := ties same
    omega
  · omega

/-- Additivity of scores once the degree and rank identities
for a typed quotient have been supplied. -/
theorem threshold_score_difference (degreeU degreeF degreeQ rankU rankF rankQ t : Int)
    (degrees : degreeU = degreeF + degreeQ) (ranks : rankU = rankF + rankQ) :
    (degreeU-t*rankU)-(degreeF-t*rankF) = degreeQ-t*rankQ := by
  rw [degrees, ranks, Int.mul_add]
  omega

/-- Uniqueness of a descent along a surjective quotient map. -/
theorem descent_unique {M Q T : Type} (q : M → Q) (f g : Q → T)
    (onto : ∀ y, ∃ x, q x = y) (same : ∀ x, f (q x) = g (q x)) :
    f = g := by
  funext y
  obtain ⟨x, hx⟩ := onto y
  rw [← hx]
  exact same x

/-- An algebraic section proposes the same witness as ordinary composition.
Fibre constancy verifies the factor equation; surjectivity of the original
map transfers to the witness. No metric bound is asserted here. -/
theorem descent_along_section {M Q T : Type} (q : M → Q) (h : M → T) (s : Q → M)
    (sectionId : ∀ y, q (s y) = y)
    (fibres : ∀ x x', q x = q x' → h x = h x') :
    (∀ x, h (s (q x)) = h x) ∧
      ((∀ z, ∃ x, h x = z) → ∀ z, ∃ y, h (s y) = z) := by
  have factor : ∀ x, h (s (q x)) = h x := fun x => fibres _ _ (sectionId (q x))
  refine ⟨factor, ?_⟩
  intro onto z
  obtain ⟨x, hx⟩ := onto z
  exact ⟨q x, (factor x).trans hx⟩

/-- Two-step lower chain bound, after the induced map is supplied.
The existing slope contradiction proves that the induced map is
zero; surjectivity makes the target a singleton. The existence,
metric bound and slope premises of this map are not inferred here. -/
theorem chain_vanishing_trivializes_target {Q T : Type} (g : Q → T) (zero : T)
    (onto : ∀ y, ∃ x, g x = y)
    (nonzero : (∃ x, g x ≠ zero) →
      ∃ (t a b c d : Int), t ≤ a ∧ a ≤ b+c ∧ b ≤ d ∧ d+c < t) :
    ∀ y, y = zero := by
  intro y
  obtain ⟨x, hx⟩ := onto y
  apply Classical.byContradiction
  intro hy
  obtain ⟨t, a, b, c, d, h1, h2, h3, h4⟩ := nonzero ⟨x, fun hz => hy (hx.symm.trans hz)⟩
  exact vanishing_contradiction t a b c d h1 h2 h3 h4

/-- The order complement swaps a closed primal cut and a strict dual cut. -/
theorem dual_cut_endpoints (s t : Int) :
    (¬ t ≤ s ↔ -t < -s) ∧ (¬ t < s ↔ -t ≤ -s) := by
  constructor <;> (constructor <;> intro h <;> omega)

/-- Read a supporting-face step from a supplied polygon increment.
The rank cost is subtracted once per slot, not once per block. -/
theorem support_step_comparison (left right slope t : Int) (increment : right-left = slope) :
    (left ≤ right-t ↔ t ≤ slope) ∧ (left = right-t ↔ t = slope) := by
  constructor <;> (constructor <;> intro h <;> omega)

/-- The order payload of using an isometry and its inverse.
The two preservation premises can come from the shifted-map theorem. -/
theorem invariant_of_inverse_closed {X : Type} (P : X → Prop) (f g : X → X)
    (inv : ∀ x, g (f x) = x)
    (forward : ∀ x, P x → P (f x)) (reverse : ∀ x, P x → P (g x)) :
    ∀ x, P x ↔ P (f x) := by
  intro x
  constructor
  · exact forward x
  · intro hx
    have h := reverse (f x) hx
    rw [inv] at h
    exact h

/-- Count strict stages once module ranks have been supplied.
No construction of a vector-space structure over a number field. -/
theorem stage_count_le_rank (s : Nat) (r : Nat → Nat) (h0 : r 0 = 0)
    (steps : ∀ i, i < s → r i < r (i+1)) : s ≤ r s := by
  induction s with
  | zero => omega
  | succ s ih =>
    have prev := ih (fun i hi => steps i (by omega))
    have top := steps s (by omega)
    omega

/-- The arithmetic cancellation for a new determinant-line generator:
an ideal-norm log loss appears with coefficient two in a squared Gram ledger. -/
theorem determinant_generator_cancellation (ideal gram scale : Int) :
    2*(ideal-scale) + (gram+2*scale) = 2*ideal + gram := by
  omega

/-- All slopes receive the same ambient normalization offset. -/
theorem common_offset_preserves_order (x y offset : Int) :
    x-offset ≤ y-offset ↔ x ≤ y := by
  constructor <;> intro h <;> omega

/-- A common extreme witness identifies both order residuals as cones.
The high/low membership and order directions are assumptions, not
consequences of slope or graph data in this theorem. -/
theorem threshold_residual_cones {X : Type} (le : X → X → Prop)
    (high low : X → Prop) (f : X) (hf : high f) (lf : low f)
    (high_le : ∀ a, high a → le a f)
    (le_low : ∀ b, low b → le f b)
    (step : ∀ {a b c}, le a b → le b c → le a c) :
    (∀ b, (∀ a, high a → le a b) ↔ le f b) ∧
      (∀ a, (∀ b, low b → le a b) ↔ le a f) := by
  constructor
  · intro b
    constructor
    · intro upper
      exact upper f hf
    · intro head a ha
      exact step (high_le a ha) head
  · intro a
    constructor
    · intro lower
      exact lower f lf
    · intro head b hb
      exact step head (le_low b hb)

/-- The order payload of removing the coordinates above a threshold:
any present outside coordinate contradicts a short total norm. -/
theorem short_support_has_no_outside {I : Type} (present outside : I → Prop)
    (component : I → Int) (total cutoff : Int)
    (short : total ≤ cutoff)
    (bounds : ∀ i, present i → component i ≤ total)
    (strict : ∀ i, present i → outside i → cutoff < component i) :
    ∀ i, present i → ¬ outside i := by
  intro i hp ho
  have hb := bounds i hp
  have hs := strict i hp ho
  omega

/-- The order payload of the Gram–Schmidt comparison. Both
containments have already been translated to rank implications. -/
theorem rank_threshold_sandwich
    (nd lower upper : Int)
    (reaches : ∀ t, t < lower → t < nd)
    (at_upper : nd ≤ upper) : lower ≤ nd ∧ nd ≤ upper := by
  refine ⟨?_, at_upper⟩
  apply Classical.byContradiction
  intro hn
  have h : nd < lower := by omega
  have := reaches nd h
  omega

/-- The order payload of using a positive power encoding: once
both weak comparisons are reflected, equality and strictness follow. -/
theorem exact_trichotomy_of_weak (d t encodedD encodedT : Int)
    (left : d ≤ t ↔ encodedD ≤ encodedT)
    (right : t ≤ d ↔ encodedT ≤ encodedD) :
    (d < t ↔ encodedD < encodedT) ∧ (d = t ↔ encodedD = encodedT) := by
  constructor
  · constructor
    · intro h
      have hl := left.mp (show d ≤ t by omega)
      apply Classical.byContradiction
      intro hn
      have hr := right.mpr (show encodedT ≤ encodedD by omega)
      omega
    · intro h
      have hl := left.mpr (show encodedD ≤ encodedT by omega)
      apply Classical.byContradiction
      intro hn
      have hr := right.mp (show t ≤ d by omega)
      omega
  · constructor
    · intro h
      have hl := left.mp (show d ≤ t by omega)
      have hr := right.mp (show t ≤ d by omega)
      omega
    · intro h
      have hl := left.mpr (show encodedD ≤ encodedT by omega)
      have hr := right.mpr (show encodedT ≤ encodedD by omega)
      omega

/-- XLVII: additive order after a common positive Fourier prefactor
has been accounted for, with scaled masses in integer units.
The bound on the nonconstant-frequency remainder is a premise. -/
theorem mass_remainder_sandwich
    (base budget remainder : Int) (hb : 0 ≤ budget)
    (lo : -budget ≤ remainder) (hi : remainder ≤ budget) :
    base - budget ≤ base + remainder ∧
    base + remainder ≤ base + budget ∧ base ≤ base + budget := by omega

/-- XLVIII: increasing a cutoff preserves an upper bound on its
tail. An antitone functional in integer cutoff units is a premise. -/
theorem weaken_tail_bound (tail : Int → Int) (tight weak limit : Int)
    (anti : ∀ a b, a ≤ b → tail b ≤ tail a)
    (threshold : tight ≤ weak) (bound : tail tight ≤ limit) :
    tail weak ≤ limit :=
  Int.le_trans (anti tight weak threshold) bound

/-- XLIX: after scaling to common integer units, isolate the origin
budget in a Gaussian mass self-bound. The hypothesis on the remainder
encodes the tail fraction being at most one half. -/
theorem mass_self_bound_at_half
    (nonzeroMass originBudget remainder : Int)
    (tailEstimate : nonzeroMass ≤ originBudget + remainder)
    (half : remainder + remainder ≤ nonzeroMass) :
    nonzeroMass ≤ originBudget + originBudget := by omega

/-- L: summing pointwise ordered weights preserves the majorant.
The finite lists of event weights and majorants have paired entries;
no assertion about infinite lattice sums is made here. -/
theorem sum_paired_majorant (weights : List (Int × Int))
    (h : ∀ p ∈ weights, p.1 ≤ p.2) :
    (weights.map Prod.fst).sum ≤ (weights.map Prod.snd).sum := by
  induction weights with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 ≤ p.2 := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- LI: squaring the action halves the supplied even ring degree
and doubles module rank without changing the integral rank.
Only the numerical rank identity is asserted here. -/
theorem restrict_scalars_rank (z k half : Nat)
    (original : z = k * (half + half)) : z = (k + k) * half := by
  simpa [Nat.mul_add, Nat.add_mul] using original

/-- LII: a uniform cap for each scaled eigenvalue caps the trace sum.
The supplied sequence and cap are exact integer units only. -/
theorem sum_uniform_cap (values : List Int) (cap : Int)
    (bound : ∀ x ∈ values, x ≤ cap) :
    values.sum ≤ (values.map (fun _ => cap)).sum := by
  let paired := values.map (fun x => (x, cap))
  have h : ∀ p ∈ paired, p.1 ≤ p.2 := by
    intro p hp
    change p ∈ values.map (fun x => (x, cap)) at hp
    rcases List.mem_map.1 hp with ⟨x, hx, rfl⟩
    exact bound x hx
  simpa [paired, List.map_map, Function.comp_def] using sum_paired_majorant paired h

/-- LIII: one strict tagged weight plus weak paired order on the
other terms gives a strict finite sum comparison. -/
theorem sum_paired_strict_with_base (weights : List (Int × Int)) (a b : Int)
    (strict : a < b) (weak : ∀ p ∈ weights, p.1 ≤ p.2) :
    a + (weights.map Prod.fst).sum < b + (weights.map Prod.snd).sum := by
  have tail := sum_paired_majorant weights weak
  omega

/-- LIV: strict shortening precludes motion of the witness, after
which a positive self-pairing forbids the preserved pairing. -/
theorem minimal_moved_contradiction
    (ny nv q bv : Int) (movedV : Prop)
    (nonzeroLength : 0 < nv) (lengthBound : 4 * nv ≤ 2 * ny)
    (minimality : movedV → ny ≤ nv) (positivePairing : 0 < bv)
    (fixedPairing : (¬ movedV) → q = q + 4 * bv) : False := by
  have fixedV : ¬ movedV := by
    intro hm
    have hmin := minimality hm
    omega
  have hp := fixedPairing fixedV
  omega

/-- If two elements and their product are self-inverse, they commute.
Nothing from the lattice geometry is asserted by this calculation. -/
theorem commute_if_squares_eq_identity {M : Type} (mul : M → M → M)
    (e a b : M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (left : ∀ x, mul e x = x) (right : ∀ x, mul x e = x)
    (aa : mul a a = e) (bb : mul b b = e)
    (ab : mul (mul a b) (mul a b) = e) :
    mul a b = mul b a := by
  have aab : mul a (mul a b) = b := by rw [← assoc, aa, left]
  calc
    mul a b = mul (mul a e) b := by rw [right]
    _ = mul (mul a (mul (mul a b) (mul a b))) b := by rw [ab]
    _ = mul (mul (mul a (mul a b)) (mul a b)) b := by
      exact congrArg (fun x => mul x b) (assoc a (mul a b) (mul a b)).symm
    _ = mul (mul b (mul a b)) b := by rw [aab]
    _ = mul (mul b a) (mul b b) := by
      rw [← assoc b a b, assoc (mul b a) b b]
    _ = mul b a := by rw [bb, right]

/-- For an order-reversing encoding, the weak comparisons give
the reversed strict test and the unchanged equality test.
Integer inputs stand for an abstract ordered ledger. -/
theorem reversed_trichotomy_of_weak (d t encodedD encodedT : Int)
    (left : t ≤ d ↔ encodedD ≤ encodedT)
    (right : d ≤ t ↔ encodedT ≤ encodedD) :
    (t < d ↔ encodedD < encodedT) ∧ (d = t ↔ encodedD = encodedT) := by
  have negLeft : -d ≤ -t ↔ encodedD ≤ encodedT := by
    exact (show -d ≤ -t ↔ t ≤ d by omega).trans left
  have negRight : -t ≤ -d ↔ encodedT ≤ encodedD := by
    exact (show -t ≤ -d ↔ d ≤ t by omega).trans right
  have h := exact_trichotomy_of_weak (-d) (-t) encodedD encodedT negLeft negRight
  exact ⟨(show t < d ↔ -d < -t by omega).trans h.1,
    (show d = t ↔ -d = -t by omega).trans h.2⟩

/-- Weights one and two turn squared-coordinate units into a
finite ledger bounded by twice the coordinate total.
Weights and nonnegative coordinate units are supplied, not
inferred from a trace basis. -/
theorem sum_trace_weight_cap (weights : List (Int × Int))
    (units_nonneg : ∀ p ∈ weights, 0 ≤ p.2)
    (weights_one_or_two : ∀ p ∈ weights, p.1 = 1 ∨ p.1 = 2) :
    (weights.map (fun p => p.1 * p.2)).sum ≤
      2 * (weights.map Prod.snd).sum := by
  induction weights with
  | nil => simp
  | cons p ps ih =>
    have hp := units_nonneg p (by simp)
    have hw := weights_one_or_two p (by simp)
    have tail := ih (fun q hq => units_nonneg q (by simp [hq]))
      (fun q hq => weights_one_or_two q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    rcases hw with h | h <;> rw [h] <;> omega

/-- If each signed contribution lies in a supplied symmetric
interval, their sum lies in the sum of those intervals.
No claim about which determinants supply the per-term bounds. -/
theorem sum_symmetric_intervals (entries : List (Int × Int))
    (bounds : ∀ p ∈ entries, -p.2 ≤ p.1 ∧ p.1 ≤ p.2) :
    -(entries.map Prod.snd).sum ≤ (entries.map Prod.fst).sum ∧
      (entries.map Prod.fst).sum ≤ (entries.map Prod.snd).sum := by
  induction entries with
  | nil => simp
  | cons p ps ih =>
    have hp := bounds p (by simp)
    have ht := ih (fun q hq => bounds q (by simp [hq]))
    rcases hp with ⟨hpl, hpu⟩
    rcases ht with ⟨htl, htu⟩
    simp only [List.map_cons, List.sum_cons]
    constructor <;> omega

/-- A signed list of coordinate contributions already bounded by
supplied capacities fits in any larger common radius. This composes
the interval ledger with one strict total-capacity cutoff. -/
theorem strict_radius_of_capacity (entries : List (Int × Int)) (radius : Int)
    (bounds : ∀ p ∈ entries, -p.2 ≤ p.1 ∧ p.1 ≤ p.2)
    (small : (entries.map Prod.snd).sum < radius) :
    -radius < (entries.map Prod.fst).sum ∧ (entries.map Prod.fst).sum < radius := by
  obtain ⟨hl, hu⟩ := sum_symmetric_intervals entries bounds
  constructor <;> omega

/-- Consecutive recurrence evaluations at the fixed point X = 2.
This specialization is only about integer recurrence values. -/
def chebyshevPairAtTwo : Nat → Int × Int
  | 0 => (2, 2)
  | n + 1 => let p := chebyshevPairAtTwo n; (p.2, 2 * p.2 - p.1)

theorem chebyshevPairAtTwo_constant (n : Nat) :
    chebyshevPairAtTwo n = (2, 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chebyshevPairAtTwo, ih] <;> decide

/-- Masking a supplied zero contribution does not change the
signed sum. The external place-count denominator has not
changed and is not inferred from nonzero support. -/
theorem sum_after_zero_place_mask (entries : List (Bool × Int))
    (removed_zero : ∀ p ∈ entries, p.1 = false → p.2 = 0) :
    (entries.map (fun p => if p.1 then p.2 else 0)).sum =
      (entries.map Prod.snd).sum := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q hq => removed_zero q (by simp [hq]))
    have head := removed_zero p (by simp)
    rcases p with ⟨keep, value⟩
    cases keep
    · have hvalue : value = 0 := head rfl
      simp [tail, hvalue]
    · simp [tail]

/-- For distinct supplied integer eigenvalues, the common pairing
identity forces the mixed pairing to vanish. -/
theorem distinct_eigenvalues_pair_zero (a b pairing : Int)
    (distinct : a ≠ b) (same : a * pairing = b * pairing) :
    pairing = 0 := by
  have product : (a - b) * pairing = 0 := by
    rw [Int.sub_mul, same] <;> omega
  have diff : a - b ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp product).resolve_left diff

/-- Combine the supplied image, index and duality bounds in
a common integer-scaled slope ledger. -/
theorem slope_bound_of_image_dual_ledger (mu image dual cap : Int)
    (imageEstimate : mu ≤ image + cap)
    (indexBound : image ≤ dual)
    (duality : dual = -mu) : 2 * mu ≤ cap := by
  omega

/-- Structural weak duality in a supplied flag-line degree ledger.
The flag line, its integral form, metric comparison and archimedean
mean are not constructed by this theorem. -/
theorem weak_duality_flag_line_ledger (flagSum line image dual cap : Int)
    (flag_degree : line = flagSum) (imageEstimate : line ≤ image + cap)
    (indexBound : image ≤ dual) (duality : dual = -line) :
    2 * flagSum ≤ cap := by
  have bound := slope_bound_of_image_dual_ledger line image dual cap
    imageEstimate indexBound duality
  omega

private theorem column_deficits_sum_nonnegative (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := h a (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons]
    omega

/-- At one dominance cutoff, a vanishing sum of nonnegative column
deficits forces every supplied deficit to vanish. The tableaux and
their dominance inequalities are not constructed here. -/
theorem column_deficits_zero_of_total (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x) (total : xs.sum = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := h a (by simp)
    have nonnegative : ∀ x ∈ xs, 0 ≤ x := fun x hx => h x (by simp [hx])
    have tail := column_deficits_sum_nonnegative xs nonnegative
    have combined : a + xs.sum = 0 := by simpa only [List.sum_cons] using total
    have head_zero : a = 0 := by omega
    have tail_zero : xs.sum = 0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with same | member
    · exact same.trans head_zero
    · exact ih nonnegative tail_zero x member

/-- Exact symmetric/alternating two-slot arithmetic: squared energies
add with the same factor two, and vanishing of the later alternating
coordinate makes halving the symmetric numerator integral. This is
a local check, not a highest-weight or metric decomposition theorem. -/
theorem weak_weyl_middle_slots (x y : Int) :
    (x+y)*(x+y)+(x-y)*(x-y) = 2*(x*x+y*y) ∧
      (x-y = 0 → x+y = 2*x) := by
  constructor
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    omega
  · intro later_zero
    omega

/-- Sum of adjacent row differences with a final zero row. -/
def columnDifferenceTotal (first : Int) (rest : List Int) : Int :=
  match rest with
  | [] => first
  | next :: more => first - next + columnDifferenceTotal next more

/-- Adjacent differences telescope to the first row length.
Nonnegativity of the differences is a separate shape premise. -/
theorem columnDifferenceTotal_eq_first (first : Int) (rest : List Int) :
    columnDifferenceTotal first rest = first := by
  induction rest generalizing first with
  | nil => rfl
  | cons next more ih =>
    simp only [columnDifferenceTotal, ih]
    omega

/-! LXIX: one triangular step of the fixed-weight integral ledger.
The shared scalar ideal is modeled by multiples of one integer only. -/
theorem semistandard_common_ideal_step (d x y : Int) (hy : d ∣ y) :
    d ∣ x + y ↔ d ∣ x := by
  obtain ⟨v, hv⟩ := hy
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h
    refine ⟨u - v, ?_⟩
    rw [Int.mul_sub]
    omega
  · intro h
    obtain ⟨u, hu⟩ := h
    refine ⟨u + v, ?_⟩
    rw [Int.mul_add]
    omega

/-! LXX: a scalar later-row correction drops out on its kernel. -/
theorem weak_weyl_later_correction (raw residual scale later : Int)
    (h : raw = residual + scale * later) (hk : later = 0) :
    raw = residual := by
  simpa [hk] using h

/-! LXXI: an exact size-two chart determinant is even under negation. -/
theorem tensor_square_chart_even (a b c d : Int) :
    (-a) * (-d) - (-b) * (-c) = a * d - b * c := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-! LXXII: one integer cross-multiplied hook factor decreases with offset.
The geometric ratio and positivity of its denominator are separate. -/
theorem hook_content_width_cross (a m x y : Int)
    (ham : a ≤ m) (hxy : x ≤ y) :
    (m + y) * (a + x) ≤ (m + x) * (a + y) := by
  have hd : 0 ≤ (m - a) * (y - x) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hd
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm] at *
  omega

/-! LXXIII: a one-sided retraction need not respect exchange, but
adding its exchange gives symmetry and doubles the first-axis value. -/
theorem filtered_forms_exchange (a b c : Int) :
    (a + b) + (a + c) = (a + c) + (a + b) := by omega

theorem filtered_forms_diagonal (a : Int) :
    (a + 0) + (a + 0) = 2 * a := by omega

/-! LXXIV: the first pair is evaluated only after all three later
scalar detections vanish. -/
theorem tensor_power_first_pair (a b c d : Int)
    (hb : b = 0) (hc : c = 0) (hd : d = 0) :
    a + b + c + d = a := by
  simp [hb, hc, hd]

/-! LXXV: the last scalar implication of flag uniqueness. -/
theorem weighted_flag_coordinate_unique (a b : Int)
    (h : (a - b) * (a - b) ≤ 0) : a = b := by
  have hn : 0 ≤ (a - b) * (a - b) := by
    by_cases hz : 0 ≤ a - b
    · exact Int.mul_nonneg hz hz
    · have hp : 0 ≤ -(a - b) := by omega
      have hh := Int.mul_nonneg hp hp
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hh
  have h0 : (a - b) * (a - b) = 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with k | k <;> omega

/-! LXXVI: both sides of an opposite exponent pairing cannot contract. -/
theorem isotypic_opposite_exponent (x y : Int) (hp : x + y = 0)
    (hy : 0 < y) : x < 0 := by omega

/-! LXXVII: positivity of the weighted sum of the two integer
squares in the hexagonal fixture, assuming their nonnegativity. -/
theorem hexagonal_positive_weighted_squares (a b : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a ∨ 0 < b) :
    0 < a + 3 * b := by
  rcases h with h | h <;> omega

end SlopeProof
