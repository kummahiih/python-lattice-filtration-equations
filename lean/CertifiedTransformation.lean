import LatticeFiltration

/-! A bridge from a finite graph neighborhood to a checked lattice gate
and a contextually equivalent category expression. The gate is an exact
destabilizing-difference certificate, not an implementation of Gauss
reduction. The factorization is sound independently of that gate. -/

namespace GraphAlgebra

/-- The Python optimizer subtracts only extra ports and adds only missing
ports. The two boundary terms have no frozen connections. -/
def deltaRepair {α : Type} (a : Term α) (s t : Ports α) : Term α :=
  let trimmed := sub a (boundary (fun p => a.graph.sinks p ∧ ¬ s p)
                                 (fun p => a.graph.sources p ∧ ¬ t p))
  add trimmed (boundary (fun p => s p ∧ ¬ trimmed.graph.sinks p)
                        (fun p => t p ∧ ¬ trimmed.graph.sources p))

theorem delta_repair_sinks {α : Type} (a : Term α) (s t : Ports α) (p : Port α) :
    (deltaRepair a s t).graph.sinks p ↔ s p := by
  classical
  by_cases ha : a.graph.sinks p <;> by_cases hs : s p <;>
    simp [deltaRepair, add, sub, ordinary, Graph.add, Graph.sub,
      boundary_sinks, ha, hs]

theorem delta_repair_sources {α : Type} (a : Term α) (s t : Ports α) (p : Port α) :
    (deltaRepair a s t).graph.sources p ↔ t p := by
  classical
  by_cases ha : a.graph.sources p <;> by_cases ht : t p <;>
    simp [deltaRepair, add, sub, ordinary, Graph.add, Graph.sub,
      boundary_sources, ha, ht]

theorem delta_repair_edges {α : Type} (a : Term α) (s t : Ports α) (u v : Port α) :
    (deltaRepair a s t).graph.edges u v ↔ a.graph.edges u v := by
  simp [deltaRepair, add, sub, ordinary, Graph.add, Graph.sub, boundary_no_edges]

/-- Delta repair equals full repair, even with special I/O ports. -/
theorem delta_repair_eq_repair {α : Type} (a : Term α) (s t : Ports α) :
    contextEq (deltaRepair a s t) (repair a s t) := by
  have hg : (deltaRepair a s t).graph = (repair a s t).graph := by
    apply graph_ext
    · intro p
      exact (delta_repair_sinks a s t p).trans (repair_sinks a s t p).symm
    · intro p
      exact (delta_repair_sources a s t p).trans (repair_sources a s t p).symm
    · intro u v
      exact (delta_repair_edges a s t u v).trans (repair_edges a s t u v).symm
  unfold contextEq
  change ordinary (deltaRepair a s t).graph = ordinary (repair a s t).graph
  rw [hg]

/-- A row-star is an actual upstream-style product C(S)*C(T). -/
def star {α : Type} (s t : Ports α) : Term α := mul (C s) (C t)

theorem star_edges {α : Type} (s t : Ports α) (u v : Port α) :
    (star s t).graph.edges u v ↔
      (s u ∧ t v ∧ u ≠ .identity ∧ v ≠ .identity) := by
  simp [star, mul, C, ordinary, Graph.mul, emptyEdges]

end GraphAlgebra

namespace CertifiedTransformation

open GraphAlgebra LatticeFiltration

/-- Two distinct graph rows, with finite neighborhoods without duplicates.
Literal I cannot be a frozen edge endpoint in the upstream model.
Literal O may occur as an ordinary vertex. -/
structure PairNeighborhoods (α : Type) where
  left : Port α
  right : Port α
  x : List (Port α)
  y : List (Port α)
  distinct : left ≠ right
  leftNotI : left ≠ .identity
  rightNotI : right ≠ .identity
  xNotI : Port.identity ∉ x
  yNotI : Port.identity ∉ y
  xNodup : x.Nodup
  yNodup : y.Nodup

def row {α : Type} (a : Port α) : Ports α := fun p => p = a

def leftNeighbors {α : Type} (p : PairNeighborhoods α) : Ports α :=
  fun v => v ∈ p.x

def rightNeighbors {α : Type} (p : PairNeighborhoods α) : Ports α :=
  fun v => v ∈ p.y

def shared {α : Type} (p : PairNeighborhoods α) : Ports α :=
  fun v => leftNeighbors p v ∧ rightNeighbors p v

def leftOnly {α : Type} (p : PairNeighborhoods α) : Ports α :=
  fun v => leftNeighbors p v ∧ ¬ rightNeighbors p v

def rightOnly {α : Type} (p : PairNeighborhoods α) : Ports α :=
  fun v => rightNeighbors p v ∧ ¬ leftNeighbors p v

def commonCount {α : Type} [DecidableEq α] (p : PairNeighborhoods α) : Nat :=
  (p.x.filter (fun v => decide (v ∈ p.y))).length

def leftCount {α : Type} [DecidableEq α] (p : PairNeighborhoods α) : Nat :=
  (p.x.filter (fun v => decide (v ∉ p.y))).length

def rightCount {α : Type} [DecidableEq α] (p : PairNeighborhoods α) : Nat :=
  (p.y.filter (fun v => decide (v ∉ p.x))).length

/-- The matrix is computed from the actual neighborhoods, not supplied
independently of the symbolic expression. -/
def gram {α : Type} [DecidableEq α] (p : PairNeighborhoods α) (r : Nat) : PairGram :=
  pairGram (commonCount p) (leftCount p) (rightCount p) r

theorem computed_difference_norm {α : Type} [DecidableEq α]
    (p : PairNeighborhoods α) (r : Nat) :
    normSq (gram p r) 1 (-1) = (leftCount p : Int) + rightCount p + 2 * r := by
  exact difference_norm (commonCount p) (leftCount p) (rightCount p) r

/-- Exact, decidable gate: positive regularizer, common neighborhood, and
the primitive difference direction passes the strict slope comparison. -/
def passes {α : Type} [DecidableEq α] (p : PairNeighborhoods α) (r : Nat) : Bool :=
  decide (0 < r ∧ 0 < commonCount p ∧
    normSq (gram p r) 1 (-1) * normSq (gram p r) 1 (-1) < determinant (gram p r))

theorem passes_iff {α : Type} [DecidableEq α] (p : PairNeighborhoods α) (r : Nat) :
    passes p r = true ↔
      0 < r ∧ 0 < commonCount p ∧ destabilizing (gram p r) 1 (-1) := by
  simp [passes, destabilizing]

def expanded {α : Type} (p : PairNeighborhoods α) : Term α :=
  add (star (row p.left) (leftNeighbors p))
      (star (row p.right) (rightNeighbors p))

def factored {α : Type} (p : PairNeighborhoods α) : Term α :=
  add (add (star (fun u => row p.left u ∨ row p.right u) (shared p))
           (star (row p.left) (leftOnly p)))
      (star (row p.right) (rightOnly p))

/-- The proof concerns real C,+,* expressions, not only an abstract
relation. It retains the upstream exclusion of I from frozen edges. -/
theorem factor_edges {α : Type} (p : PairNeighborhoods α) (u v : Port α) :
    (factored p).graph.edges u v ↔ (expanded p).graph.edges u v := by
  classical
  change ((star (fun w => row p.left w ∨ row p.right w) (shared p)).graph.edges u v ∨
      (star (row p.left) (leftOnly p)).graph.edges u v) ∨
      (star (row p.right) (rightOnly p)).graph.edges u v ↔
      (star (row p.left) (leftNeighbors p)).graph.edges u v ∨
      (star (row p.right) (rightNeighbors p)).graph.edges u v
  simp only [star_edges, shared, leftOnly, rightOnly]
  by_cases ha : row p.left u <;> by_cases hb : row p.right u <;>
    by_cases hx : leftNeighbors p v <;> by_cases hy : rightNeighbors p v <;>
    by_cases hu : u = .identity <;> by_cases hv : v = .identity <;>
    simp [ha, hb, hx, hy, hu, hv]

/-- Include all unmodified rows or other connections in rest, then
restore precisely the original exposed boundary using C,O,+,-. -/
def transformed {α : Type} (p : PairNeighborhoods α) (rest original : Term α) : Term α :=
  deltaRepair (add (factored p) rest) original.graph.sinks original.graph.sources

theorem transformed_sound {α : Type} (p : PairNeighborhoods α) (rest original : Term α)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, original.graph.edges u v ↔
      (expanded p).graph.edges u v ∨ rest.graph.edges u v) :
    contextEq (transformed p rest original) original := by
  unfold transformed
  have hrepair := delta_repair_eq_repair (add (factored p) rest)
    original.graph.sinks original.graph.sources
  unfold contextEq at hrepair ⊢
  rw [hrepair]
  apply repair_recovers _ original hk
  intro u v
  change ((factored p).graph.edges u v ∨ rest.graph.edges u v) ↔ original.graph.edges u v
  rw [factor_edges p u v]
  exact (he u v).symm

/-- The geometric gate decides whether to propose the transformation.
A rejected gate returns none, not a purported proof of inequivalence. -/
def guidedCandidate {α : Type} [DecidableEq α] (p : PairNeighborhoods α)
    (r : Nat) (rest original : Term α) : Option (Term α) :=
  if passes p r then some (transformed p rest original) else none

/-- Main bridge theorem: a returned proposal carries a computed lattice
certificate and full contextual equality, given the edge decomposition of
the original ordinary term. The edge decomposition is the graph-side
precondition, independent of geometry. -/
theorem guidedCandidate_sound {α : Type} [DecidableEq α]
    (p : PairNeighborhoods α) (r : Nat) (rest original result : Term α)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, original.graph.edges u v ↔
      (expanded p).graph.edges u v ∨ rest.graph.edges u v)
    (h : guidedCandidate p r rest original = some result) :
    (0 < r ∧ 0 < commonCount p ∧ destabilizing (gram p r) 1 (-1)) ∧
      contextEq result original := by
  by_cases hp : passes p r = true
  · have hr : transformed p rest original = result := by
      simpa [guidedCandidate, hp] using h
    exact ⟨(passes_iff p r).mp hp, hr ▸ transformed_sound p rest original hk he⟩
  · simp [guidedCandidate, hp] at h

/-- The gate does not change the mathematical meaning of the rewrite:
even a rejected pair admits a sound transformation. It only filters
which proposals enter the search. -/
theorem guidedCandidate_complete_for_gate {α : Type} [DecidableEq α]
    (p : PairNeighborhoods α) (r : Nat) (rest original : Term α)
    (h : 0 < r ∧ 0 < commonCount p ∧ destabilizing (gram p r) 1 (-1)) :
    guidedCandidate p r rest original = some (transformed p rest original) := by
  simp [guidedCandidate, (passes_iff p r).mpr h]

/-! Concrete certificate: two rows share six destinations and each has
one exclusive destination. The input terminates its sources with O,
and the proof preserves this boundary rather than equating edge sets alone. -/

def examplePair : PairNeighborhoods Nat where
  left := .atom 10
  right := .atom 11
  x := [.atom 1, .atom 2, .atom 3, .atom 4, .atom 5, .atom 6, .atom 7]
  y := [.atom 1, .atom 2, .atom 3, .atom 4, .atom 5, .atom 6, .atom 8]
  distinct := by decide
  leftNotI := by decide
  rightNotI := by decide
  xNotI := by decide
  yNotI := by decide
  xNodup := by decide
  yNodup := by decide

theorem example_counts :
    (commonCount examplePair, leftCount examplePair, rightCount examplePair) =
      (6, 1, 1) := by decide

theorem example_computed_gram : gram examplePair 1 = ⟨8, 6, 8⟩ := by rfl

theorem example_passes : passes examplePair 1 = true := by decide

def exampleOriginal : Term Nat := mul (expanded examplePair) O

def exampleResult : Term Nat := transformed examplePair O exampleOriginal

theorem example_returned :
    guidedCandidate examplePair 1 O exampleOriginal = some exampleResult := by
  simp [guidedCandidate, example_passes, exampleResult]

theorem example_contextually_equal : contextEq exampleResult exampleOriginal := by
  apply transformed_sound examplePair O exampleOriginal
  · rfl
  · intro u v
    simp [exampleOriginal, mul, expanded, add, ordinary, O, emptyEdges]

theorem example_sources_empty (p : Port Nat) :
    ¬ exampleResult.graph.sources p := by
  have h := example_contextually_equal
  unfold contextEq at h
  rw [h]
  simp [exampleOriginal, mul, expanded, add, ordinary, O, emptyPorts]

/-- An unrelated but overlapping pair is rejected at regularizer 1. -/
def weakPair : PairNeighborhoods Nat where
  left := .atom 10
  right := .atom 11
  x := [.atom 1, .atom 2]
  y := [.atom 2, .atom 3]
  distinct := by decide
  leftNotI := by decide
  rightNotI := by decide
  xNotI := by decide
  yNotI := by decide
  xNodup := by decide
  yNodup := by decide

theorem weak_rejected :
    guidedCandidate weakPair 1 O (expanded weakPair) = none := by
  have h : passes weakPair 1 = false := by decide
  simp [guidedCandidate, h]

end CertifiedTransformation


namespace GraphAlgebra

/-- The expanded four-row equation, with Boolean column membership. -/
def fourExpanded {α : Type} (ra rb rc rd : Ports α)
    (a b c d : Port α → Bool) : Term α :=
  add (add (star ra (fun v => a v = true)) (star rb (fun v => b v = true)))
      (add (star rc (fun v => c v = true)) (star rd (fun v => d v = true)))

/-- The five possible occupied balanced signatures. Empty signatures
do not contribute edges; arbitrary exposed boundaries are repaired later. -/
def fourGrouped {α : Type} (ra rb rc rd : Ports α)
    (a b c d : Port α → Bool) : Term α :=
  add (add
    (star (fun u => ra u ∨ rc u)
      (fun v => a v = true ∧ b v = false ∧ c v = true ∧ d v = false))
    (star (fun u => ra u ∨ rd u)
      (fun v => a v = true ∧ b v = false ∧ c v = false ∧ d v = true)))
    (add (add
      (star (fun u => rb u ∨ rc u)
        (fun v => a v = false ∧ b v = true ∧ c v = true ∧ d v = false))
      (star (fun u => rb u ∨ rd u)
        (fun v => a v = false ∧ b v = true ∧ c v = false ∧ d v = true)))
      (star (fun u => ra u ∨ rb u ∨ rc u ∨ rd u)
        (fun v => a v = true ∧ b v = true ∧ c v = true ∧ d v = true)))

theorem four_grouped_edges {α : Type} (ra rb rc rd : Ports α)
    (a b c d : Port α → Bool)
    (h : ∀ v, (a v).toNat + (b v).toNat = (c v).toNat + (d v).toNat)
    (u v : Port α) :
    (fourGrouped ra rb rc rd a b c d).graph.edges u v ↔
    (fourExpanded ra rb rc rd a b c d).graph.edges u v := by
  have hv := balanced_four_signatures (a v) (b v) (c v) (d v) (h v)
  clear h
  simp only [fourGrouped, fourExpanded, add, ordinary, Graph.add, star_edges]
  rcases hv with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ |
    ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ <;>
    by_cases huI : u = .identity <;> by_cases hvI : v = .identity <;>
    simp [ha,hb,hc,hd,huI,hvI,or_assoc]

/-- Balanced incidence plus an explicit unchanged residual edge term
suffices for a contextual category rewrite after full boundary repair.
The finite Gram norm calculation that discovers the premise is separate. -/
theorem four_grouped_context {α : Type} (ra rb rc rd : Ports α)
    (a b c d : Port α → Bool) (rest original : Term α)
    (h : ∀ v, (a v).toNat + (b v).toNat = (c v).toNat + (d v).toNat)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, (add (fourExpanded ra rb rc rd a b c d) rest).graph.edges u v ↔
      original.graph.edges u v) :
    contextEq (repair (add (fourGrouped ra rb rc rd a b c d) rest)
      original.graph.sinks original.graph.sources) original := by
  apply repair_recovers _ _ hk
  intro u v
  exact (by
    simp only [add, ordinary, Graph.add]
    rw [four_grouped_edges ra rb rc rd a b c d h u v] :
    (add (fourGrouped ra rb rc rd a b c d) rest).graph.edges u v ↔
    (add (fourExpanded ra rb rc rd a b c d) rest).graph.edges u v).trans (he u v)

end GraphAlgebra


namespace GraphAlgebra

/-- The Boolean formula for the unique missing incidence. -/
def missingBit (a b c : Bool) : Bool :=
  ((a || b) && !c) || (a && b)

theorem missing_bit_necessary (a b c d : Bool)
    (h : a.toNat + b.toNat = c.toNat + d.toNat) :
    d = missingBit a b c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [missingBit]

/-- The two containment conditions suffice for the construction. -/
theorem missing_bit_sufficient (a b c : Bool)
    (h₁ : a && b = true → c = true)
    (h₂ : c = true → a || b = true) :
    a.toNat + b.toNat = c.toNat + (missingBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> simp_all [missingBit]

theorem missing_bit_unique (a b c d e : Bool)
    (hd : a.toNat + b.toNat = c.toNat + d.toNat)
    (he : a.toNat + b.toNat = c.toNat + e.toNat) : d = e :=
  (missing_bit_necessary a b c d hd).trans
    (missing_bit_necessary a b c e he).symm

/-- The actual category + and - expression, with a common re-rooted row.
Port repair is intentionally separate from this edge statement. -/
def inferredStar {α : Type} (p : Ports α) (a b c : Port α → Bool) : Term α :=
  let x := star p (fun v => a v = true)
  let y := star p (fun v => b v = true)
  let z := star p (fun v => c v = true)
  add (sub (add x y) z) (sub x (sub x y))

theorem inferred_star_edges {α : Type} (p : Ports α)
    (a b c d : Port α → Bool)
    (h : ∀ v, (a v).toNat + (b v).toNat = (c v).toNat + (d v).toNat)
    (u v : Port α) :
    (inferredStar p a b c).graph.edges u v ↔
      (star p (fun w => d w = true)).graph.edges u v := by
  have hd := missing_bit_necessary (a v) (b v) (c v) (d v) (h v)
  clear h
  simp only [inferredStar, add, sub, ordinary, Graph.add, Graph.sub, star_edges]
  rw [hd]
  by_cases hp : p u <;> by_cases hu : u = .identity <;>
    by_cases hv : v = .identity <;> cases ha : a v <;>
    cases hb : b v <;> cases hc : c v <;>
    simp [hp,hu,hv,ha,hb,hc,missingBit]

/-- Adding the inferred star and repairing the boundary recovers a
complete ordinary term, provided its remaining edges are the known rest.
The theorem does not identify that term with the incomplete graph. -/
theorem inferred_completion_context {α : Type} (p : Ports α)
    (a b c d : Port α → Bool) (rest original : Term α)
    (h : ∀ v, (a v).toNat + (b v).toNat = (c v).toNat + (d v).toNat)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, (add rest (star p (fun w => d w = true))).graph.edges u v ↔
      original.graph.edges u v) :
    contextEq (repair (add rest (inferredStar p a b c))
      original.graph.sinks original.graph.sources) original := by
  apply repair_recovers _ _ hk
  intro u v
  exact (by
    simp only [add, ordinary, Graph.add]
    rw [inferred_star_edges p a b c d h u v] :
    (add rest (inferredStar p a b c)).graph.edges u v ↔
    (add rest (star p (fun w => d w = true))).graph.edges u v).trans (he u v)

end GraphAlgebra


namespace GraphAlgebra

/-- Binary digit and carry are determined even though the equation
alone would not determine two real-valued unknowns. -/
theorem carry_bits_necessary (a b d e : Bool)
    (h : a.toNat + b.toNat = d.toNat + 2 * e.toNat) :
    d = ((a && !b) || (b && !a)) ∧ e = (a && b) := by
  cases a <;> cases b <;> cases d <;> cases e <;> simp_all

theorem carry_bits_sufficient (a b : Bool) :
    a.toNat + b.toNat =
      ((a && !b) || (b && !a)).toNat + 2 * (a && b).toNat := by
  cases a <;> cases b <;> decide

end GraphAlgebra


namespace GraphAlgebra

def xorBit (a b : Bool) : Bool := (a && !b) || (b && !a)
def majorityBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Composing two binary carries and their disjoint union determines
the parity and majority incidences of three observed bits. -/
theorem composed_adder (a b c s h p k m : Bool)
    (h₁ : a.toNat + b.toNat = s.toNat + 2 * h.toNat)
    (h₂ : s.toNat + c.toNat = p.toNat + 2 * k.toNat)
    (h₃ : h.toNat + k.toNat = m.toNat) :
    p = xorBit (xorBit a b) c ∧ m = majorityBit a b c := by
  obtain ⟨hs, hh⟩ := carry_bits_necessary a b s h h₁
  obtain ⟨hp, hk⟩ := carry_bits_necessary s c p k h₂
  subst s
  subst h
  subst p
  subst k
  cases a <;> cases b <;> cases c <;> cases m <;>
    simp_all [xorBit, majorityBit]

/-- Linear combinations eliminate the cyclic dependencies. -/
theorem cycle_elimination (a b c d e f : Int)
    (h₁ : d+e=a) (h₂ : e+f=b) (h₃ : d+f=c) :
    2*d=a-b+c ∧ 2*e=a+b-c ∧ 2*f= -a+b+c := by
  omega

/-- A repaired append retains old edges and adds precisely new ones. -/
theorem repaired_append_edges {α : Type} (a b : Term α) (u v : Port α) :
    (repair (add a b) a.graph.sinks a.graph.sources).graph.edges u v ↔
      a.graph.edges u v ∨ b.graph.edges u v := by
  rw [repair_edges]
  rfl

/-- Two consecutive repaired additions have the same edges and exposed
interfaces as one repaired addition of both discoveries. -/
theorem composed_repaired_append {α : Type} (a b c : Term α) :
    contextEq
      (repair (add (repair (add a b) a.graph.sinks a.graph.sources) c)
        a.graph.sinks a.graph.sources)
      (repair (add (add a b) c) a.graph.sinks a.graph.sources) := by
  have hg : (repair (add (repair (add a b) a.graph.sinks a.graph.sources) c)
        a.graph.sinks a.graph.sources).graph =
      (repair (add (add a b) c) a.graph.sinks a.graph.sources).graph := by
    apply graph_ext
    · intro u; simp only [repair_sinks]
    · intro v; simp only [repair_sources]
    · intro u v; simp only [repair_edges, add, ordinary, Graph.add]
  exact congrArg ordinary hg

end GraphAlgebra


namespace GraphAlgebra

/-- Recover the short carry-union premise from the raw full-adder basis.
The division is justified in integer arithmetic, not category addition. -/
theorem recover_carry_union (a b c s h p k m : Int)
    (h₁ : a+b=s+2*h) (h₂ : s+c=p+2*k)
    (h₃ : a+b+c=p+2*m) :
    h+k=m := by
  omega

/-- Conversely the recovered premise and the two carry equations imply
the raw total relation: rational spanning suffices for zero constraints. -/
theorem recover_total_relation (a b c s h p k m : Int)
    (h₁ : a+b=s+2*h) (h₂ : s+c=p+2*k)
    (h₃ : h+k=m) :
    a+b+c=p+2*m := by
  omega

/-- A primitive line obtained by dividing a nonzero integer multiple
of a certified zero relation is also a zero relation. -/
theorem divided_zero_relation (d x : Int) (hd : d ≠ 0)
    (h : d*x=0) : x=0 := by
  exact (Int.mul_eq_zero.mp h).resolve_left hd

end GraphAlgebra

namespace GraphAlgebra

/-- Distinct nonzero signed weights, not negatives of each other,
make all four binary sums distinct. This is a sufficient condition
for local two-bit decoding, independent of the scheduling score. -/
theorem weighted_pair_unique (p q : Int) (a b c d : Bool)
    (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) (hopp : p ≠ -q)
    (h : p * Int.ofNat a.toNat + q * Int.ofNat b.toNat =
      p * Int.ofNat c.toNat + q * Int.ofNat d.toNat) :
    a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Bool.toNat] at h <;> simp <;> omega

end GraphAlgebra

namespace GraphAlgebra

/-- A signed nested difference determines the remaining binary bit. -/
theorem signed_difference_bits (a b d : Bool)
    (h : a.toNat = b.toNat + d.toNat) :
    d = (a && !b) ∧ (b = true → a = true) := by
  cases a <;> cases b <;> cases d <;> simp_all

theorem signed_difference_sufficient (a b : Bool)
    (h : b = true → a = true) :
    a.toNat = b.toNat + (a && !b).toNat := by
  cases a <;> cases b <;> simp_all

/-- The arithmetic difference determines the frozen edges of an actual
re-rooted category subtraction. It need not preserve its exposed ports. -/
theorem signed_difference_edges {α : Type} (p : Ports α)
    (a b d : Port α → Bool)
    (h : ∀ v, (a v).toNat = (b v).toNat + (d v).toNat)
    (u v : Port α) :
    (sub (star p (fun w => a w = true)) (star p (fun w => b w = true))).graph.edges u v ↔
      (star p (fun w => d w = true)).graph.edges u v := by
  have hd := (signed_difference_bits (a v) (b v) (d v) (h v)).1
  simp only [sub, ordinary, Graph.sub, star_edges]
  rw [hd]
  by_cases hp : p u <;> by_cases hu : u = .identity <;>
    by_cases hv : v = .identity <;> cases ha : a v <;> cases hb : b v <;>
    simp [hp,hu,hv,ha,hb]

/-- Under the independent complete-edge premise, repairing the boundary
turns the signed difference construction into a contextual equality. -/
theorem signed_difference_context {α : Type} (p : Ports α)
    (a b d : Port α → Bool) (rest original : Term α)
    (h : ∀ v, (a v).toNat = (b v).toNat + (d v).toNat)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, (add rest (star p (fun w => d w = true))).graph.edges u v ↔
      original.graph.edges u v) :
    contextEq (repair (add rest
      (sub (star p (fun w => a w = true)) (star p (fun w => b w = true))))
      original.graph.sinks original.graph.sources) original := by
  apply repair_recovers _ _ hk
  intro u v
  exact (by
    simp only [add, ordinary, Graph.add]
    rw [signed_difference_edges p a b d h u v] :
    (add rest (sub (star p (fun w => a w = true))
      (star p (fun w => b w = true)))).graph.edges u v ↔
    (add rest (star p (fun w => d w = true))).graph.edges u v).trans (he u v)

theorem complement_bits (a d : Bool) (h : a.toNat + d.toNat = 1) :
    d = !a := by
  cases a <;> cases d <;> simp_all

/-- Integer signed residuals update a binary bit only on compatible
columns. A positive residual forces a new bit; a negative one removes it. -/
theorem residual_update_bits (a d : Bool) (r : Int)
    (h : Int.ofNat d.toNat = Int.ofNat a.toNat + r) :
    (r = 1 → a = false ∧ d = true) ∧
    (r = -1 → a = true ∧ d = false) ∧
    (r = 0 → d = a) := by
  cases a <;> cases d <;> simp [Bool.toNat] at h <;> simp <;> omega

end GraphAlgebra

namespace GraphAlgebra

/-- A known positive summand forces the other incidence to zero,
even if a full row is not observed. -/
theorem observed_split_positive (a d e : Bool)
    (h : a.toNat = d.toNat + e.toNat) (hd : d = true) :
    a = true ∧ e = false := by
  cases a <;> cases d <;> cases e <;> simp_all

theorem observed_split_zero (a d e : Bool)
    (h : a.toNat = d.toNat + e.toNat) (ha : a = false) :
    d = false ∧ e = false := by
  cases a <;> cases d <;> cases e <;> simp_all

/-- Exact cardinality saturation for two remaining binary positions. -/
theorem cardinality_two_zero (d e : Bool)
    (h : d.toNat + e.toNat = 0) : d = false ∧ e = false := by
  cases d <;> cases e <;> simp_all

theorem cardinality_two_full (d e : Bool)
    (h : d.toNat + e.toNat = 2) : d = true ∧ e = true := by
  cases d <;> cases e <;> simp_all

/-- One observed bit and exact row counts distinguish the two
complementary singleton realizations of the same split Gram. -/
theorem masked_split_two_columns (dx dy ex ey : Bool)
    (hx : dx.toNat + ex.toNat = 1)
    (hy : dy.toNat + ey.toNat = 1)
    (hd : dx.toNat + dy.toNat = 1)
    (observed : dx = true) :
    dy = false ∧ ex = false ∧ ey = true := by
  cases dx <;> cases dy <;> cases ex <;> cases ey <;> simp_all

/-- Restricting the two known neighborhoods to a column region
preserves the signed-difference formula on exactly that region. -/
theorem masked_difference_edges {α : Type} (p R : Ports α)
    (a b d : Port α → Bool)
    (h : ∀ v, R v → (a v).toNat = (b v).toNat + (d v).toNat)
    (u v : Port α) :
    (sub (star p (fun w => R w ∧ a w = true))
      (star p (fun w => R w ∧ b w = true))).graph.edges u v ↔
      (star p (fun w => R w ∧ d w = true)).graph.edges u v := by
  classical
  by_cases hr : R v
  · have hd := (signed_difference_bits (a v) (b v) (d v) (h v hr)).1
    simp only [sub, ordinary, Graph.sub, star_edges]
    rw [hd]
    by_cases hp : p u <;> by_cases hu : u = .identity <;>
      by_cases hv : v = .identity <;> cases ha : a v <;> cases hb : b v <;>
      simp [hr,hp,hu,hv,ha,hb]
  · simp [sub, ordinary, Graph.sub, star_edges,hr]

end GraphAlgebra

namespace GraphAlgebra

/-- Two-column overlap saturation at the lower or upper bounds.
The corresponding finite-sum argument is given in the documentation. -/
theorem overlap_lower_two (l₁ l₂ p₁ p₂ : Nat)
    (h₁ : l₁ ≤ p₁) (h₂ : l₂ ≤ p₂) (h : p₁+p₂=l₁+l₂) :
    p₁=l₁ ∧ p₂=l₂ := by omega

theorem overlap_upper_two (u₁ u₂ p₁ p₂ : Nat)
    (h₁ : p₁ ≤ u₁) (h₂ : p₂ ≤ u₂) (h : p₁+p₂=u₁+u₂) :
    p₁=u₁ ∧ p₂=u₂ := by omega

theorem product_one_bits (a b : Bool)
    (h : a.toNat*b.toNat=1) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

theorem product_zero_positive (a b : Bool)
    (h : a.toNat*b.toNat=0) (ha : a=true) : b=false := by
  cases a <;> cases b <;> simp_all

/-- A retained zero product restricts the collective relation even
when neither of the two product bits is individually observed. -/
theorem weighted_overlap_carry (d e f : Bool)
    (h : 2=d.toNat+e.toNat+2*f.toNat)
    (hp : d.toNat*e.toNat=0) :
    d=false ∧ e=false ∧ f=true := by
  cases d <;> cases e <;> cases f <;> simp_all

/-- Intersection in the actual graph operators, not category
multiplication: X-(X-Y) on two re-rooted stars. -/
theorem overlap_intersection_edges {α : Type} (p A B : Ports α) (u v : Port α) :
    (sub (star p A) (sub (star p A) (star p B))).graph.edges u v ↔
      (star p (fun w => A w ∧ B w)).graph.edges u v := by
  classical
  by_cases ha : A v <;> by_cases hb : B v <;>
    by_cases hp : p u <;> by_cases hu : u = .identity <;>
    by_cases hv : v = .identity <;>
    simp [sub, ordinary, Graph.sub, star_edges,ha,hb,hp,hu,hv]

end GraphAlgebra

namespace GraphAlgebra

/-- On a column with no carry or D incidence, the input
pair cannot both be positive. -/
theorem project_ab_without_d (a b d e f : Bool)
    (h : a.toNat+b.toNat=d.toNat+e.toNat+2*f.toNat)
    (hd : d=false) (hf : f=false) :
    a.toNat*b.toNat=0 := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> simp_all

/-- With no carry, retained B*D=0 excludes A*B=1. -/
theorem project_ab_without_bd (a b d e f : Bool)
    (h : a.toNat+b.toNat=d.toNat+e.toNat+2*f.toNat)
    (hf : f=false) (hp : b.toNat*d.toNat=0) :
    a.toNat*b.toNat=0 := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> simp_all

/-- The remaining saturated product forces positive bits and the
collective relation then forces the remaining positive output. -/
theorem projected_positive_suffix (a b d e f : Bool)
    (h : a.toNat+b.toNat=d.toNat+e.toNat+2*f.toNat)
    (hb : b=true) (hd : d=true) (hf : f=false)
    (hp : a.toNat*b.toNat=1) :
    a=true ∧ e=true := by
  have ha := (product_one_bits a b hp).1
  subst a
  subst b
  subst d
  subst f
  cases e <;> simp [Bool.toNat] at h <;> simp <;> omega

/-- A named projected region, after excluding the observed domain,
has the frozen edges of the new positive incidence star. -/
theorem projected_region_edges {α : Type} (p U Z K : Ports α) (u v : Port α) :
    (sub (sub (star p U) (star p Z)) (star p K)).graph.edges u v ↔
      (star p (fun w => U w ∧ ¬ Z w ∧ ¬ K w)).graph.edges u v := by
  classical
  by_cases hu : U v <;> by_cases hz : Z v <;> by_cases hk : K v <;>
    by_cases hp : p u <;> by_cases hi : u = .identity <;>
    by_cases hj : v = .identity <;>
    simp [sub, ordinary, Graph.sub, star_edges,hu,hz,hk,hp,hi,hj]

end GraphAlgebra
