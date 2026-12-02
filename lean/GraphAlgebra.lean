import Std

/-! A predicate-set model of the upstream Python graph algebra.
The connector is fixed throughout. An edge (u,v) connects source u
to sink v. The port type separates ordinary atoms from literal I/O
used as atoms inside C. I is a special pass-through endpoint;
O as an atom is an ordinary endpoint, just as in the Python code.
This file is distinct from the Set/product reading in CategoryEquations. -/

namespace GraphAlgebra

inductive Port (α : Type) where
  | atom : α → Port α
  | identity : Port α
  | zero : Port α
  deriving DecidableEq

abbrev Ports (α : Type) := Port α → Prop
abbrev Edges (α : Type) := Port α → Port α → Prop

inductive Kind where
  | ordinary
  | identity
  | zero
  deriving DecidableEq

structure Graph (α : Type) where
  sinks : Ports α
  sources : Ports α
  edges : Edges α

structure Term (α : Type) where
  graph : Graph α
  kind : Kind

def emptyPorts {α : Type} : Ports α := fun _ => False
def emptyEdges {α : Type} : Edges α := fun _ _ => False

def C {α : Type} (s : Ports α) : Term α :=
  ⟨⟨s, s, emptyEdges⟩, .ordinary⟩

def I {α : Type} : Term α :=
  ⟨⟨fun p => p = .identity, fun p => p = .identity, emptyEdges⟩, .identity⟩

def O {α : Type} : Term α :=
  ⟨⟨emptyPorts, emptyPorts, emptyEdges⟩, .zero⟩

def ordinary {α : Type} (g : Graph α) : Term α := ⟨g, .ordinary⟩

def Graph.add {α : Type} (a b : Graph α) : Graph α :=
  ⟨fun p => a.sinks p ∨ b.sinks p,
   fun p => a.sources p ∨ b.sources p,
   fun u v => a.edges u v ∨ b.edges u v⟩

def Graph.sub {α : Type} (a b : Graph α) : Graph α :=
  ⟨fun p => a.sinks p ∧ ¬ b.sinks p,
   fun p => a.sources p ∧ ¬ b.sources p,
   fun u v => a.edges u v ∧ ¬ b.edges u v⟩

def add {α : Type} (a b : Term α) : Term α := ordinary (a.graph.add b.graph)
def sub {α : Type} (a b : Term α) : Term α := ordinary (a.graph.sub b.graph)

/-- Ordinary multiplication. I endpoints propagate the opposite boundary
and do not create frozen connections. O used as an atom is not filtered. -/
def Graph.mul {α : Type} (a b : Graph α) : Graph α :=
  ⟨fun p => (a.sinks p ∧ p ≠ .identity) ∨ (a.sinks .identity ∧ b.sinks p),
   fun p => (b.sources p ∧ p ≠ .identity) ∨ (b.sources .identity ∧ a.sources p),
   fun u v => a.edges u v ∨ b.edges u v ∨
     (a.sources u ∧ b.sinks v ∧ u ≠ .identity ∧ v ≠ .identity)⟩

/-- Dispatch order follows Identity.__mul__, Zero.__mul__, then
EquationTerm.__mul__ (right identity/zero shortcuts before generic product).
Every binary operation constructs an ordinary MediateTerm. -/
def mul {α : Type} (a b : Term α) : Term α :=
  ordinary <| match a.kind with
  | .identity => b.graph
  | .zero => ⟨emptyPorts, b.graph.sources, b.graph.edges⟩
  | .ordinary => match b.kind with
    | .identity => a.graph
    | .zero => ⟨a.graph.sinks, emptyPorts, a.graph.edges⟩
    | .ordinary => a.graph.mul b.graph

/-- Python-style graph equality forgets literal dispatch. -/
def graphEq {α : Type} (a b : Term α) : Prop := a.graph = b.graph

/-- Contextual equality retains literal dispatch and both boundaries. -/
def contextEq {α : Type} (a b : Term α) : Prop := a = b

theorem graph_ext {α : Type} {a b : Graph α}
    (hs : ∀ p, a.sinks p ↔ b.sinks p)
    (ht : ∀ p, a.sources p ↔ b.sources p)
    (he : ∀ u v, a.edges u v ↔ b.edges u v) : a = b := by
  have h₁ : a.sinks = b.sinks := funext (fun p => propext (hs p))
  have h₂ : a.sources = b.sources := funext (fun p => propext (ht p))
  have h₃ : a.edges = b.edges := funext (fun u => funext (fun v => propext (he u v)))
  cases a
  cases b
  simp_all

theorem context_congruence {α : Type} {a a' b b' : Term α}
    (ha : contextEq a a') (hb : contextEq b b') :
    contextEq (add a b) (add a' b') ∧
    contextEq (sub a b) (sub a' b') ∧
    contextEq (mul a b) (mul a' b') := by
  unfold contextEq at *
  subst a'
  subst b'
  exact ⟨rfl, rfl, rfl⟩

/-- The two equal graph values have different multiplication dispatch. -/
theorem identity_graph_equal {α : Type} : graphEq (I : Term α) (add I I) := by
  apply graph_ext
  · intro p; simp [I, add, ordinary, Graph.add]
  · intro p; simp [I, add, ordinary, Graph.add]
  · intro u v; simp [I, add, ordinary, Graph.add, emptyEdges]

theorem identity_not_context_equal {α : Type} :
    ¬ contextEq (I : Term α) (add I I) := by
  intro h
  have hk := congrArg Term.kind h
  simp [I, add, ordinary] at hk

theorem identity_zero_counterexample {α : Type} :
    ¬ graphEq (mul (I : Term α) O) (mul (add I I) O) := by
  intro h
  have hp := congrArg (fun g : Graph α => g.sinks Port.identity) h
  simp [mul, I, O, add, ordinary, Graph.add, emptyPorts] at hp

/-- Construct an edge-free term with independently chosen exposed sets,
using exactly C(S)*O + O*C(T). -/
def boundary {α : Type} (s t : Ports α) : Term α :=
  add (mul (C s) O) (mul O (C t))

theorem boundary_sinks {α : Type} (s t : Ports α) (p : Port α) :
    (boundary s t).graph.sinks p ↔ s p := by
  simp [boundary, add, mul, ordinary, Graph.add, C, O, emptyPorts]

theorem boundary_sources {α : Type} (s t : Ports α) (p : Port α) :
    (boundary s t).graph.sources p ↔ t p := by
  simp [boundary, add, mul, ordinary, Graph.add, C, O, emptyPorts]

theorem boundary_no_edges {α : Type} (s t : Ports α) (u v : Port α) :
    ¬ (boundary s t).graph.edges u v := by
  simp [boundary, add, mul, ordinary, Graph.add, C, O, emptyEdges]

/-- Remove the existing boundary without removing any connections, then
restore the requested one. The Python implementation uses smaller delta
sets for cost; this equivalent specification is the simple full repair. -/
def repair {α : Type} (a : Term α) (s t : Ports α) : Term α :=
  add (sub a (boundary a.graph.sinks a.graph.sources)) (boundary s t)

theorem repair_sinks {α : Type} (a : Term α) (s t : Ports α) (p : Port α) :
    (repair a s t).graph.sinks p ↔ s p := by
  simp [repair, add, sub, ordinary, Graph.add, Graph.sub, boundary_sinks]

theorem repair_sources {α : Type} (a : Term α) (s t : Ports α) (p : Port α) :
    (repair a s t).graph.sources p ↔ t p := by
  simp [repair, add, sub, ordinary, Graph.add, Graph.sub, boundary_sources]

theorem repair_edges {α : Type} (a : Term α) (s t : Ports α) (u v : Port α) :
    (repair a s t).graph.edges u v ↔ a.graph.edges u v := by
  simp [repair, add, sub, ordinary, Graph.add, Graph.sub, boundary_no_edges]

/-- Same connections plus repaired endpoints recover the original ordinary term. -/
theorem repair_recovers {α : Type} (candidate original : Term α)
    (hk : original.kind = .ordinary)
    (he : ∀ u v, candidate.graph.edges u v ↔ original.graph.edges u v) :
    contextEq (repair candidate original.graph.sinks original.graph.sources) original := by
  have hg : (repair candidate original.graph.sinks original.graph.sources).graph =
      original.graph := by
    apply graph_ext
    · exact repair_sinks candidate original.graph.sinks original.graph.sources
    · exact repair_sources candidate original.graph.sinks original.graph.sources
    · intro u v
      exact (repair_edges candidate original.graph.sinks original.graph.sources u v).trans (he u v)
  unfold contextEq
  have hkind : (repair candidate original.graph.sinks original.graph.sources).kind =
      original.kind := by
    simpa [repair, add, ordinary] using hk.symm
  generalize h : repair candidate original.graph.sinks original.graph.sources = r at *
  cases r
  cases original
  simp_all

/-- Union factoring at the relation level. The common neighborhood is
represented once, and the two residual neighborhoods remain separate. -/
theorem pair_factor_edges {α : Type} (a b x y : Ports α) (u v : Port α) :
    (a u ∧ x v ∨ b u ∧ y v) ↔
      ((a u ∨ b u) ∧ (x v ∧ y v) ∨
       a u ∧ (x v ∧ ¬ y v) ∨ b u ∧ (y v ∧ ¬ x v)) := by
  classical
  by_cases ha : a u <;> by_cases hb : b u <;>
    by_cases hx : x v <;> by_cases hy : y v <;> simp [ha, hb, hx, hy]

/-- Four balanced incidence bits admit only cross pairs or all four.
This is the discrete premise behind the collective geometric gate. -/
theorem balanced_four_signatures (a b c d : Bool)
    (h : a.toNat + b.toNat = c.toNat + d.toNat) :
    (a = false ∧ b = false ∧ c = false ∧ d = false) ∨
    (a = true ∧ b = false ∧ c = true ∧ d = false) ∨
    (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
    (a = false ∧ b = true ∧ c = true ∧ d = false) ∨
    (a = false ∧ b = true ∧ c = false ∧ d = true) ∨
    (a = true ∧ b = true ∧ c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

end GraphAlgebra

namespace GraphAlgebra

/-- Equality of the two ordinary pass-through flags. -/
def Balanced {α : Type} (g : Graph α) : Prop :=
  g.sinks .identity ↔ g.sources .identity

def GraphLe {α : Type} (a b : Graph α) : Prop :=
  (∀ p, a.sinks p → b.sinks p) ∧
  (∀ p, a.sources p → b.sources p) ∧
  (∀ u v, a.edges u v → b.edges u v)

def passUnit {α : Type} : Graph α :=
  (C (fun p => p = .identity)).graph

theorem balanced_closed {α : Type} (a b : Graph α)
    (ha : Balanced a) (hb : Balanced b) : Balanced (a.mul b) := by
  simp [Balanced, Graph.mul] at *
  grind

/-- Only the middle flag equality is needed for associativity
of ordinary multiplication; no literal dispatch is assumed. -/
theorem balanced_mul_assoc {α : Type} (a b c : Graph α)
    (hb : Balanced b) : (a.mul b).mul c = a.mul (b.mul c) := by
  unfold Balanced at hb
  apply graph_ext
  · intro p
    simp only [Graph.mul]
    grind
  · intro p
    simp only [Graph.mul]
    grind
  · intro u v
    simp only [Graph.mul]
    grind

theorem passUnit_left {α : Type} (a : Graph α) :
    passUnit.mul a = a := by
  apply graph_ext
  · intro p
    simp [passUnit, C, Graph.mul]
  · intro p
    simp only [passUnit, C, Graph.mul]
    grind
  · intro u v
    simp [passUnit, C, Graph.mul, emptyEdges]
    <;> grind

theorem passUnit_right {α : Type} (a : Graph α) :
    a.mul passUnit = a := by
  apply graph_ext
  · intro p
    simp only [passUnit, C, Graph.mul]
    grind
  · intro p
    simp [passUnit, C, Graph.mul]
  · intro u v
    simp [passUnit, C, Graph.mul, emptyEdges]
    <;> grind

theorem graphLe_mul {α : Type} {a b c d : Graph α}
    (h : GraphLe a b) (k : GraphLe c d) :
    GraphLe (a.mul c) (b.mul d) := by
  rcases h with ⟨hs,ht,he⟩
  rcases k with ⟨ks,kt,ke⟩
  refine ⟨?_,?_,?_⟩
  · intro p
    simp only [Graph.mul]
    grind
  · intro p
    simp only [Graph.mul]
    grind
  · intro u v
    simp only [Graph.mul]
    grind

theorem graph_join_universal {α : Type} (a b c : Graph α) :
    GraphLe (a.add b) c ↔ GraphLe a c ∧ GraphLe b c := by
  simp only [GraphLe, Graph.add]
  grind

theorem graph_meet_universal {α : Type} (a b c : Graph α) :
    GraphLe c (a.sub (a.sub b)) ↔ GraphLe c a ∧ GraphLe c b := by
  classical
  simp only [GraphLe, Graph.sub]
  grind

def cliqueGraph {α : Type} (s : Ports α) : Graph α :=
  ⟨s,s,fun u v => s u ∧ s v⟩

theorem clique_realized {α : Type} (s : Ports α) (h : ¬ s .identity) :
    (C s).graph.mul (C s).graph = cliqueGraph s := by
  apply graph_ext
  · intro p
    simp only [C, Graph.mul, cliqueGraph]
    grind
  · intro p
    simp only [C, Graph.mul, cliqueGraph]
    grind
  · intro u v
    simp only [C, Graph.mul, cliqueGraph, emptyEdges]
    grind

theorem clique_left_identity {α : Type} (a : Graph α)
    (hs : ¬ a.sinks .identity) (ht : ¬ a.sources .identity)
    (h : ∀ u v, a.sinks u → a.sinks v → a.edges u v) :
    (cliqueGraph a.sinks).mul a = a := by
  apply graph_ext
  · intro p
    simp only [cliqueGraph, Graph.mul]
    grind
  · intro p
    simp only [cliqueGraph, Graph.mul]
    grind
  · intro u v
    simp only [cliqueGraph, Graph.mul]
    grind

theorem clique_right_identity {α : Type} (a : Graph α)
    (hs : ¬ a.sinks .identity) (ht : ¬ a.sources .identity)
    (h : ∀ u v, a.sources u → a.sources v → a.edges u v) :
    a.mul (cliqueGraph a.sources) = a := by
  apply graph_ext
  · intro p
    simp only [cliqueGraph, Graph.mul]
    grind
  · intro p
    simp only [cliqueGraph, Graph.mul]
    grind
  · intro u v
    simp only [cliqueGraph, Graph.mul]
    grind

theorem clique_left_necessary {α : Type} (a : Graph α)
    (h : (cliqueGraph a.sinks).mul a = a) :
    ∀ u v, a.sinks u → a.sinks v → a.edges u v := by
  intro u v hu hv
  have hh : ((cliqueGraph a.sinks).mul a).edges u v :=
    Or.inl ⟨hu,hv⟩
  rwa [h] at hh

theorem clique_right_necessary {α : Type} (a : Graph α)
    (h : a.mul (cliqueGraph a.sources) = a) :
    ∀ u v, a.sources u → a.sources v → a.edges u v := by
  intro u v hu hv
  have hh : (a.mul (cliqueGraph a.sources)).edges u v :=
    Or.inr (Or.inl ⟨hu,hv⟩)
  rwa [h] at hh

theorem matched_product_union {α : Type} (a b : Graph α)
    (hmatch : a.sources = b.sinks)
    (hclique : ∀ u v, a.sources u → a.sources v → a.edges u v)
    (u v : Port α) :
    (a.mul b).edges u v ↔ a.edges u v ∨ b.edges u v := by
  simp only [Graph.mul]
  rw [← hmatch]
  grind

/-- Actual ordinary middle term with an unmatched I port destroys
associativity of the unrestricted upstream multiplication. -/
theorem unbalanced_assoc_counterexample :
    ¬ graphEq
      (mul (mul (C (fun p : Port Bool => p = .atom false))
                 (mul (C (fun p => p = .identity)) O))
           (C (fun p => p = .atom true)))
      (mul (C (fun p : Port Bool => p = .atom false))
           (mul (mul (C (fun p => p = .identity)) O)
                (C (fun p => p = .atom true)))) := by
  intro h
  have hp := congrArg (fun g : Graph Bool => g.edges (.atom false) (.atom true)) h
  simp [mul, C, O, ordinary, Graph.mul, emptyEdges, emptyPorts] at hp

end GraphAlgebra

namespace GraphAlgebra

/-- All ordinary graph squares preserve the boundary; idempotence
is exactly containment of the new cross-port rectangle. -/
theorem graph_idempotent_iff {α : Type} (a : Graph α) :
    a.mul a = a ↔
      (∀ u v, a.sources u → a.sinks v → u ≠ .identity →
        v ≠ .identity → a.edges u v) := by
  constructor
  · intro h u v hu hv hi hj
    have hh : (a.mul a).edges u v := Or.inr (Or.inr ⟨hu,hv,hi,hj⟩)
    rwa [h] at hh
  · intro h
    apply graph_ext
    · intro p
      simp only [Graph.mul]
      grind
    · intro p
      simp only [Graph.mul]
      grind
    · intro u v
      simp only [Graph.mul]
      grind

theorem graph_square_closed {α : Type} (a : Graph α) :
    (a.mul a).mul (a.mul a) = a.mul a := by
  apply (graph_idempotent_iff _).2
  intro u v
  simp only [Graph.mul]
  grind

/-- The nonpassing Karoubi arrows have exactly the stated boundaries
and contain both object edge sets. Cross products are already
contained by idempotence of the objects. -/
theorem nonpass_karoubi_iff {α : Type} (a b m : Graph α)
    (ha : ¬ a.sinks .identity) (hat : ¬ a.sources .identity)
    (hb : ¬ b.sinks .identity) (hbt : ¬ b.sources .identity)
    (hia : a.mul a = a) (hib : b.mul b = b) :
    (a.mul m = m ∧ m.mul b = m) ↔
      (m.sinks = a.sinks ∧ m.sources = b.sources ∧
       (∀ u v, a.edges u v → m.edges u v) ∧
       (∀ u v, b.edges u v → m.edges u v)) := by
  have ea := (graph_idempotent_iff a).1 hia
  have eb := (graph_idempotent_iff b).1 hib
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_,?_,?_⟩
    · funext p
      apply propext
      have h := congrArg (fun g : Graph α => g.sinks p) h₁
      simp only [Graph.mul] at h
      grind
    · funext p
      apply propext
      have h := congrArg (fun g : Graph α => g.sources p) h₂
      simp only [Graph.mul] at h
      grind
    · intro u v h
      have hh : (a.mul m).edges u v := Or.inl h
      rwa [h₁] at hh
    · intro u v h
      have hh : (m.mul b).edges u v := Or.inr (Or.inl h)
      rwa [h₂] at hh
  · rintro ⟨hs,ht,he,hf⟩
    constructor
    · apply graph_ext
      · intro p; simp only [Graph.mul,hs]; grind
      · intro p; simp only [Graph.mul,ht]; grind
      · intro u v; simp only [Graph.mul,hs]; grind
    · apply graph_ext
      · intro p; simp only [Graph.mul,hs]; grind
      · intro p; simp only [Graph.mul,ht]; grind
      · intro u v; simp only [Graph.mul,ht]; grind

/-- Reversing the two arrow products preserves their combined edge
sets when no new rectangle is needed in either composition. -/
theorem union_split_obstruction (e f h k : Prop)
    (h₁ : (e ∨ f) ↔ h) (h₂ : (f ∨ e) ↔ k) :
    h ↔ k := by grind

/-- The covering-pair product has intersection as its unique
mediator. These pointwise laws extend to sets by extensionality. -/
theorem covering_product_mediator (x y a b : Prop)
    (cover : x ∨ y) (ha : x → a) (hb : y → b) :
    ((a ∧ b) ∨ x ↔ a) ∧ ((a ∧ b) ∨ y ↔ b) := by grind

theorem covering_product_unique (x y m : Prop) (cover : x ∨ y) :
    ((m ∨ x) ∧ (m ∨ y) ↔ m ∨ (x ∧ y)) := by grind

end GraphAlgebra

namespace GraphAlgebra

/-- A typed category model of the full Karoubi envelope of balanced
ordinary graphs, with laws proved from the original graph product. -/
structure KObj (α : Type) where
  graph : Graph α
  balanced : Balanced graph
  idem : graph.mul graph = graph

structure KHom {α : Type} (a b : KObj α) where
  graph : Graph α
  balanced : Balanced graph
  left_fixed : a.graph.mul graph = graph
  right_fixed : graph.mul b.graph = graph

theorem KHom.ext_graph {α : Type} {a b : KObj α}
    {f g : KHom a b} (h : f.graph = g.graph) : f = g := by
  cases f
  cases g
  simp_all

def KHom.identity {α : Type} (a : KObj α) : KHom a a :=
  ⟨a.graph,a.balanced,a.idem,a.idem⟩

def KHom.then {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c) : KHom a c where
  graph := f.graph.mul g.graph
  balanced := balanced_closed _ _ f.balanced g.balanced
  left_fixed := by
    rw [← balanced_mul_assoc a.graph f.graph g.graph f.balanced, f.left_fixed]
  right_fixed := by
    rw [balanced_mul_assoc f.graph g.graph c.graph g.balanced, g.right_fixed]

theorem KHom.identity_then {α : Type} {a b : KObj α} (f : KHom a b) :
    (identity a).then f = f := by
  apply ext_graph
  exact f.left_fixed

theorem KHom.then_identity {α : Type} {a b : KObj α} (f : KHom a b) :
    f.then (identity b) = f := by
  apply ext_graph
  exact f.right_fixed

theorem KHom.then_assoc {α : Type} {a b c d : KObj α}
    (f : KHom a b) (g : KHom b c) (h : KHom c d) :
    (f.then g).then h = f.then (g.then h) := by
  apply ext_graph
  exact balanced_mul_assoc _ _ _ g.balanced

/-- Passing flags compose by conjunction, hence nonpassing arrows
form a two-sided composition ideal in the typed category. -/
theorem KHom.then_passes {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c) :
    (f.then g).graph.sinks .identity ↔
      f.graph.sinks .identity ∧ g.graph.sinks .identity := by
  simp [KHom.then, Graph.mul]

theorem KHom.nonpass_ideal_left {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c) (hf : ¬ f.graph.sinks .identity) :
    ¬ (f.then g).graph.sinks .identity := by
  rw [then_passes]
  grind

theorem KHom.nonpass_ideal_right {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c) (hg : ¬ g.graph.sinks .identity) :
    ¬ (f.then g).graph.sinks .identity := by
  rw [then_passes]
  grind

/-- Full left boundary of the middle object absorbs any new
rectangle in composition, by the right fixed-point equation. -/
theorem KHom.full_left_edge_union {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c)
    (h : ∀ p : Port α, p ≠ .identity → b.graph.sinks p) (u v : Port α) :
    (f.then g).graph.edges u v ↔ f.graph.edges u v ∨ g.graph.edges u v := by
  have fixed := congrArg (fun z : Graph α => z.edges u v) f.right_fixed
  simp only [Graph.mul] at fixed
  simp only [KHom.then, Graph.mul]
  grind

theorem KHom.full_right_edge_union {α : Type} {a b c : KObj α}
    (f : KHom a b) (g : KHom b c)
    (h : ∀ p : Port α, p ≠ .identity → b.graph.sources p) (u v : Port α) :
    (f.then g).graph.edges u v ↔ f.graph.edges u v ∨ g.graph.edges u v := by
  have fixed := congrArg (fun z : Graph α => z.edges u v) g.left_fixed
  simp only [Graph.mul] at fixed
  simp only [KHom.then, Graph.mul]
  grind

end GraphAlgebra

namespace GraphAlgebra

/-- Original graph addition distributes on each side of the ordinary
product. These laws do not assert preservation of the empty join. -/
theorem graph_mul_add {α : Type} (a b c : Graph α) :
    a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  apply graph_ext
  · intro p; simp only [Graph.mul, Graph.add]; grind
  · intro p; simp only [Graph.mul, Graph.add]; grind
  · intro u v; simp only [Graph.mul, Graph.add]; grind

theorem graph_add_mul {α : Type} (a b c : Graph α) :
    (a.add b).mul c = (a.mul c).add (b.mul c) := by
  apply graph_ext
  · intro p; simp only [Graph.mul, Graph.add]; grind
  · intro p; simp only [Graph.mul, Graph.add]; grind
  · intro u v; simp only [Graph.mul, Graph.add]; grind

def KHom.join {α : Type} {a b : KObj α}
    (f g : KHom a b) : KHom a b where
  graph := f.graph.add g.graph
  balanced := by
    have hf := f.balanced
    have hg := g.balanced
    simp only [Balanced, Graph.add] at *
    grind
  left_fixed := by rw [graph_mul_add, f.left_fixed, g.left_fixed]
  right_fixed := by rw [graph_add_mul, f.right_fixed, g.right_fixed]

theorem KHom.join_then {α : Type} {a b c : KObj α}
    (f g : KHom a b) (h : KHom b c) :
    (f.join g).then h = (f.then h).join (g.then h) := by
  apply ext_graph
  exact graph_add_mul _ _ _

theorem KHom.then_join {α : Type} {a b c : KObj α}
    (f : KHom a b) (g h : KHom b c) :
    f.then (g.join h) = (f.then g).join (f.then h) := by
  apply ext_graph
  exact graph_mul_add _ _ _

/-- The unary implication constraints are closed under both meet and join.
The finite dependency representation uses these pointwise laws. -/
theorem unary_dependency_lattice (a b c d : Prop)
    (h : a → b) (k : c → d) :
    ((a ∧ c) → (b ∧ d)) ∧ ((a ∨ c) → (b ∨ d)) := by
  grind

/-- The lifted zero is a new constructor, not the original literal O
nor any ordinary graph, even the least graph of the hom. -/
abbrev ZHom {α : Type} (a b : KObj α) := Option (KHom a b)

def zId {α : Type} (a : KObj α) : ZHom a a :=
  some (KHom.identity a)

def zComp {α : Type} {a b c : KObj α}
    (f : ZHom a b) (g : ZHom b c) : ZHom a c :=
  match f, g with
  | some x, some y => some (x.then y)
  | _, _ => none

def zJoin {α : Type} {a b : KObj α}
    (f g : ZHom a b) : ZHom a b :=
  match f, g with
  | some x, some y => some (x.join y)
  | none, y => y
  | x, none => x

theorem zComp_assoc {α : Type} {a b c d : KObj α}
    (f : ZHom a b) (g : ZHom b c) (h : ZHom c d) :
    zComp (zComp f g) h = zComp f (zComp g h) := by
  cases f <;> cases g <;> cases h <;> simp [zComp, KHom.then_assoc]

theorem zComp_identity_left {α : Type} {a b : KObj α} (f : ZHom a b) :
    zComp (zId a) f = f := by
  cases f <;> simp [zComp, zId, KHom.identity_then]

theorem zComp_identity_right {α : Type} {a b : KObj α} (f : ZHom a b) :
    zComp f (zId b) = f := by
  cases f <;> simp [zComp, zId, KHom.then_identity]

theorem zComp_zero_left {α : Type} {a b c : KObj α} (f : ZHom b c) :
    zComp (none : ZHom a b) f = none := by
  cases f <;> rfl

theorem zComp_zero_right {α : Type} {a b c : KObj α} (f : ZHom a b) :
    zComp f (none : ZHom b c) = none := by
  cases f <;> rfl

theorem zComp_join_left {α : Type} {a b c : KObj α}
    (f g : ZHom a b) (h : ZHom b c) :
    zComp (zJoin f g) h = zJoin (zComp f h) (zComp g h) := by
  cases f <;> cases g <;> cases h <;> simp [zComp, zJoin, KHom.join_then]

theorem zComp_join_right {α : Type} {a b c : KObj α}
    (f : ZHom a b) (g h : ZHom b c) :
    zComp f (zJoin g h) = zJoin (zComp f g) (zComp f h) := by
  cases f <;> cases g <;> cases h <;> simp [zComp, zJoin, KHom.then_join]

end GraphAlgebra


namespace GraphAlgebra

/-- Constant part and maximal raw cap for an unknown right operand.
Identity-port conditions here retain the full graph dispatch formula. -/
def rightConstant {α : Type} (a h : Graph α) : Prop :=
  (∀ v, a.sinks v → v ≠ .identity → h.sinks v) ∧
  (∀ u v, a.edges u v → h.edges u v)

def rightCap {α : Type} (a h : Graph α) : Graph α where
  sinks := fun v => (a.sinks .identity → h.sinks v) ∧
    (∀ u, a.sources u → u ≠ .identity → v ≠ .identity → h.edges u v)
  sources := fun v => (v ≠ .identity → h.sources v) ∧
    (v = .identity → ∀ u, a.sources u → h.sources u)
  edges := h.edges

theorem graph_right_cap {α : Type} (a x h : Graph α) :
    GraphLe (a.mul x) h ↔ rightConstant a h ∧ GraphLe x (rightCap a h) := by
  constructor
  · rintro ⟨hs, ht, he⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro v hv hn
      exact hs v (Or.inl ⟨hv, hn⟩)
    · intro u v huv
      exact he u v (Or.inl huv)
    · intro v hv
      refine ⟨?_, ?_⟩
      · intro ha
        exact hs v (Or.inr ⟨ha, hv⟩)
      · intro u hu hi hj
        exact he u v (Or.inr (Or.inr ⟨hu, hv, hi, hj⟩))
    · intro v hv
      refine ⟨?_, ?_⟩
      · intro hn
        exact ht v (Or.inl ⟨hv, hn⟩)
      · intro hi u hu
        subst v
        exact ht u (Or.inr ⟨hv, hu⟩)
    · intro u v huv
      exact he u v (Or.inr (Or.inl huv))
  · rintro ⟨⟨cs, ce⟩, ⟨xs, xt, xe⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rcases hv with ⟨ha, hn⟩ | ⟨ha, hx⟩
      · exact cs v ha hn
      · exact (xs v hx).1 ha
    · intro v hv
      rcases hv with ⟨hx, hn⟩ | ⟨hx, ha⟩
      · exact (xt v hx).1 hn
      · exact (xt .identity hx).2 rfl v ha
    · intro u v hv
      rcases hv with ha | hx | ⟨ha, hx, hi, hj⟩
      · exact ce u v ha
      · exact xe u v hx
      · exact (xs v hx).2 u ha hi hj

/-- Dual raw cap for an unknown left operand. -/
def leftConstant {α : Type} (a h : Graph α) : Prop :=
  (∀ v, a.sources v → v ≠ .identity → h.sources v) ∧
  (∀ u v, a.edges u v → h.edges u v)

def leftCap {α : Type} (a h : Graph α) : Graph α where
  sinks := fun v => (v ≠ .identity → h.sinks v) ∧
    (v = .identity → ∀ u, a.sinks u → h.sinks u)
  sources := fun u => (a.sources .identity → h.sources u) ∧
    (∀ v, a.sinks v → u ≠ .identity → v ≠ .identity → h.edges u v)
  edges := h.edges

theorem graph_left_cap {α : Type} (a x h : Graph α) :
    GraphLe (x.mul a) h ↔ leftConstant a h ∧ GraphLe x (leftCap a h) := by
  constructor
  · rintro ⟨hs, ht, he⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro v hv hn
      exact ht v (Or.inl ⟨hv, hn⟩)
    · intro u v huv
      exact he u v (Or.inr (Or.inl huv))
    · intro v hv
      refine ⟨?_, ?_⟩
      · intro hn
        exact hs v (Or.inl ⟨hv, hn⟩)
      · intro hi u hu
        subst v
        exact hs u (Or.inr ⟨hv, hu⟩)
    · intro u hu
      refine ⟨?_, ?_⟩
      · intro ha
        exact ht u (Or.inr ⟨ha, hu⟩)
      · intro v hv hi hj
        exact he u v (Or.inr (Or.inr ⟨hu, hv, hi, hj⟩))
    · intro u v huv
      exact he u v (Or.inl huv)
  · rintro ⟨⟨ct, ce⟩, ⟨xs, xt, xe⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rcases hv with ⟨hx, hn⟩ | ⟨hx, ha⟩
      · exact (xs v hx).1 hn
      · exact (xs .identity hx).2 rfl v ha
    · intro v hv
      rcases hv with ⟨ha, hn⟩ | ⟨ha, hx⟩
      · exact ct v ha hn
      · exact (xt v hx).1 ha
    · intro u v hv
      rcases hv with hx | ha | ⟨hx, ha, hi, hj⟩
      · exact xe u v hx
      · exact ce u v ha
      · exact (xt u hx).2 v ha hi hj

theorem KHom.right_cap_iff {α : Type} {a b c : KObj α}
    (f : KHom a b) (x : KHom b c) (h : KHom a c) :
    GraphLe (f.then x).graph h.graph ↔
      rightConstant f.graph h.graph ∧ GraphLe x.graph (rightCap f.graph h.graph) :=
  graph_right_cap _ _ _

theorem KHom.left_cap_iff {α : Type} {a b c : KObj α}
    (f : KHom b c) (x : KHom a b) (h : KHom a c) :
    GraphLe (x.then f).graph h.graph ↔
      leftConstant f.graph h.graph ∧ GraphLe x.graph (leftCap f.graph h.graph) :=
  graph_left_cap _ _ _

/-- If a typed greatest inequality factor is available, equality is
attainable precisely when its own composite attains the bound. -/
theorem KHom.right_residual_exact {α : Type} {a b c : KObj α}
    (f : KHom a b) (h : KHom a c) (r : KHom b c)
    (feasible : GraphLe (f.then r).graph h.graph)
    (greatest : ∀ x : KHom b c, GraphLe (f.then x).graph h.graph → GraphLe x.graph r.graph) :
    (∃ x : KHom b c, f.then x = h) ↔ f.then r = h := by
  constructor
  · rintro ⟨x, hx⟩
    have hh : GraphLe (f.then x).graph h.graph := by
      rw [hx]
      exact ⟨fun _ z => z, fun _ z => z, fun _ _ z => z⟩
    have hr := greatest x hh
    have hf : GraphLe f.graph f.graph := ⟨fun _ z => z, fun _ z => z, fun _ _ z => z⟩
    have lower : GraphLe (f.then x).graph (f.then r).graph := graphLe_mul hf hr
    rw [hx] at lower
    rcases feasible with ⟨s₁,t₁,e₁⟩
    rcases lower with ⟨s₂,t₂,e₂⟩
    apply KHom.ext_graph
    apply graph_ext
    · intro p; exact ⟨s₁ p,s₂ p⟩
    · intro p; exact ⟨t₁ p,t₂ p⟩
    · intro u v; exact ⟨e₁ u v,e₂ u v⟩
  · intro hx
    exact ⟨r,hx⟩

end GraphAlgebra


namespace GraphAlgebra

/-- Order in the lifted hom, with the new bottom strictly below all
ordinary arrows. -/
def zLe {α : Type} {a b : KObj α} (x y : ZHom a b) : Prop :=
  match x, y with
  | none, _ => True
  | some _, none => False
  | some u, some v => GraphLe u.graph v.graph

theorem graphLe_chain {α : Type} {a b c : Graph α}
    (h : GraphLe a b) (k : GraphLe b c) : GraphLe a c := by
  rcases h with ⟨hs,ht,he⟩
  rcases k with ⟨ks,kt,ke⟩
  exact ⟨fun p hp => ks p (hs p hp),
    fun p hp => kt p (ht p hp),
    fun u v huv => ke u v (he u v huv)⟩

theorem zLe_refl {α : Type} {a b : KObj α} (x : ZHom a b) :
    zLe x x := by
  cases x <;> simp [zLe, GraphLe]

theorem zLe_chain {α : Type} {a b : KObj α} {x y z : ZHom a b}
    (h : zLe x y) (k : zLe y z) : zLe x z := by
  cases x <;> cases y <;> cases z <;> simp [zLe] at *
  exact graphLe_chain h k

theorem zComp_mono {α : Type} {a b c : KObj α}
    {x x' : ZHom a b} {y y' : ZHom b c}
    (hx : zLe x x') (hy : zLe y y') :
    zLe (zComp x y) (zComp x' y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp [zLe,zComp] at *
  exact graphLe_mul hx hy

theorem zLe_join_iff {α : Type} {a b : KObj α} (x y h : ZHom a b) :
    zLe (zJoin x y) h ↔ zLe x h ∧ zLe y h := by
  cases x <;> cases y <;> cases h <;> simp [zLe,zJoin,KHom.join,graph_join_universal]

/-- An interval-constrained upper product inequality for two unknowns. -/
def zPairOK {α : Type} {a b c : KObj α}
    (lx ux : ZHom a b) (ly uy : ZHom b c) (h : ZHom a c)
    (x : ZHom a b) (y : ZHom b c) : Prop :=
  zLe lx x ∧ zLe ly y ∧ zLe x ux ∧ zLe y uy ∧ zLe (zComp x y) h

/-- Every solution dominates a feasible lower tuple, and decreasing
coordinates within the intervals preserves feasibility. -/
theorem zPair_shrink {α : Type} {a b c : KObj α}
    {lx ux : ZHom a b} {ly uy : ZHom b c} {h : ZHom a c}
    {x x' : ZHom a b} {y y' : ZHom b c}
    (ok : zPairOK lx ux ly uy h x y)
    (hlx : zLe lx x') (hly : zLe ly y')
    (hx : zLe x' x) (hy : zLe y' y) :
    zPairOK lx ux ly uy h x' y' := by
  rcases ok with ⟨_,_,xu,yu,xy⟩
  exact ⟨hlx,hly,zLe_chain hx xu,zLe_chain hy yu,
    zLe_chain (zComp_mono hx hy) xy⟩

/-- Greatest simultaneous solution iff the greatest individual
projections fit together. The projection premises are the residual
adjunctions at the lower values, intersected with interval caps. -/
theorem zPair_greatest_iff {α : Type} {a b c : KObj α}
    (lx ux px : ZHom a b) (ly uy py : ZHom b c) (h : ZHom a c)
    (hlx : zLe lx px) (hly : zLe ly py)
    (leftProjection : ∀ x, zPairOK lx ux ly uy h x ly ↔ zLe lx x ∧ zLe x px)
    (rightProjection : ∀ y, zPairOK lx ux ly uy h lx y ↔ zLe ly y ∧ zLe y py) :
    (∃ x y, zPairOK lx ux ly uy h x y ∧
      ∀ u v, zPairOK lx ux ly uy h u v → zLe u x ∧ zLe v y) ↔
      zPairOK lx ux ly uy h px py := by
  constructor
  · rintro ⟨x,y,ok,greatest⟩
    have leftOK := (leftProjection px).2 ⟨hlx,zLe_refl px⟩
    have rightOK := (rightProjection py).2 ⟨hly,zLe_refl py⟩
    exact zPair_shrink ok hlx hly (greatest px ly leftOK).1
      (greatest lx py rightOK).2
  · intro ok
    refine ⟨px,py,ok,?_⟩
    intro x y xy
    have leftOK := zPair_shrink xy xy.1 (zLe_refl ly) (zLe_refl x) xy.2.1
    have rightOK := zPair_shrink xy (zLe_refl lx) xy.2.1 xy.1 (zLe_refl y)
    exact ⟨((leftProjection x).1 leftOK).2,((rightProjection y).1 rightOK).2⟩

/-- If both coordinates already dominate every feasible change with
the other held fixed, the pair is maximal. This is the final step of
the increasing-sweep argument. -/
theorem zPair_coordinate_maximal {α : Type} {a b c : KObj α}
    (lx ux x : ZHom a b) (ly uy y : ZHom b c) (h : ZHom a c)
    (ok : zPairOK lx ux ly uy h x y)
    (leftMax : ∀ u, zPairOK lx ux ly uy h u y → zLe u x)
    (rightMax : ∀ v, zPairOK lx ux ly uy h x v → zLe v y)
    (u : ZHom a b) (v : ZHom b c)
    (uv : zPairOK lx ux ly uy h u v)
    (hu : zLe x u) (hv : zLe y v) : zLe u x ∧ zLe v y := by
  exact ⟨leftMax u (zPair_shrink uv uv.1 ok.2.1 (zLe_refl u) hv),
    rightMax v (zPair_shrink uv ok.1 uv.2.1 hu (zLe_refl v))⟩

/-- The two-by-two generator conflict test. The general finite
version follows by repeating this distributive decomposition. -/
theorem zPair_four_products {α : Type} {a b c : KObj α}
    (x u : ZHom a b) (y v : ZHom b c) (h : ZHom a c) :
    zLe (zComp (zJoin x u) (zJoin y v)) h ↔
      (zLe (zComp x y) h ∧ zLe (zComp x v) h) ∧
      (zLe (zComp u y) h ∧ zLe (zComp u v) h) := by
  rw [zComp_join_left,zComp_join_right,zComp_join_right]
  simp only [zLe_join_iff]

end GraphAlgebra


namespace GraphAlgebra

/-- Squaring leaves both boundaries unchanged. -/
theorem graph_square_sinks {α : Type} (x : Graph α) (v : Port α) :
    (x.mul x).sinks v ↔ x.sinks v := by
  simp only [Graph.mul]
  grind

theorem graph_square_sources {α : Type} (x : Graph α) (v : Port α) :
    (x.mul x).sources v ↔ x.sources v := by
  simp only [Graph.mul]
  grind

/-- The extra constraint in a square inequality is exactly the
off-diagonal cross-port rectangle, with identity ports excluded. -/
theorem graph_square_le_iff {α : Type} (x h : Graph α) :
    GraphLe (x.mul x) h ↔ GraphLe x h ∧
      (∀ u v, x.sources u → x.sinks v → u ≠ .identity →
        v ≠ .identity → h.edges u v) := by
  constructor
  · rintro ⟨hs,ht,he⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro v hv
      exact hs v ((graph_square_sinks x v).2 hv)
    · intro v hv
      exact ht v ((graph_square_sources x v).2 hv)
    · intro u v huv
      exact he u v (Or.inl huv)
    · intro u v hu hv hi hj
      exact he u v (Or.inr (Or.inr ⟨hu,hv,hi,hj⟩))
  · rintro ⟨⟨hs,ht,he⟩,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro v hv
      exact hs v ((graph_square_sinks x v).1 hv)
    · intro v hv
      exact ht v ((graph_square_sources x v).1 hv)
    · intro u v huv
      rcases huv with ha | hb | ⟨hu,hv,hi,hj⟩
      · exact he u v ha
      · exact he u v hb
      · exact hc u v hu hv hi hj

theorem KHom.square_idempotent {α : Type} {a : KObj α} (x : KHom a a) :
    (x.then x).then (x.then x) = x.then x := by
  apply KHom.ext_graph
  exact graph_square_closed _

/-- If m is a square root of h, every typed arrow in [m,h] is
also a square root, since the square is an idempotent closure. -/
theorem KHom.square_root_interval {α : Type} {a : KObj α}
    (m x h : KHom a a) (hm : m.then m = h)
    (lo : GraphLe m.graph x.graph) (hi : GraphLe x.graph h.graph) :
    x.then x = h := by
  have hh : h.then h = h := by
    rw [← hm]
    exact KHom.square_idempotent m
  have lower : GraphLe (m.then m).graph (x.then x).graph := graphLe_mul lo lo
  have upper : GraphLe (x.then x).graph (h.then h).graph := graphLe_mul hi hi
  rw [hm] at lower
  rw [hh] at upper
  rcases lower with ⟨ls,lt,le⟩
  rcases upper with ⟨us,ut,ue⟩
  apply KHom.ext_graph
  apply graph_ext
  · intro p; exact ⟨us p,ls p⟩
  · intro p; exact ⟨ut p,lt p⟩
  · intro u v; exact ⟨ue u v,le u v⟩

/-- Diagonal AND cross terms matter when the same lifted unknown
is a join of two principal generators. -/
theorem zSquare_four_products {α : Type} {a : KObj α}
    (x y h : ZHom a a) :
    zLe (zComp (zJoin x y) (zJoin x y)) h ↔
      (zLe (zComp x x) h ∧ zLe (zComp x y) h) ∧
      (zLe (zComp y x) h ∧ zLe (zComp y y) h) :=
  zPair_four_products x y x y h

end GraphAlgebra

namespace GraphAlgebra

/-- All four boundary rectangles occur in the square of a join,
including the two cross terms omitted by individual closure. -/
theorem graph_square_join_edges {α : Type} (a b : Graph α) (u v : Port α) :
    ((a.add b).mul (a.add b)).edges u v ↔
      (a.mul a).edges u v ∨ (b.mul b).edges u v ∨
      (a.sources u ∧ b.sinks v ∧ u ≠ .identity ∧ v ≠ .identity) ∨
      (b.sources u ∧ a.sinks v ∧ u ≠ .identity ∧ v ≠ .identity) := by
  simp only [Graph.mul, Graph.add]
  grind

/-- A pointwise form of the complement-rectangle criterion. The
identity-port cases are handled separately by the graph edge law. -/
theorem square_nucleus_bit (sa ta ea pa sb tb eb pb : Prop)
    (ha : pa ∨ (¬ ta → ¬ sa → ea))
    (hb : pb ∨ (¬ tb → ¬ sb → eb)) :
    (ea ∨ eb ∨ (ta ∧ sb) ∨ (ta ∧ sa) ∨ (tb ∧ sb)) →
      (ea ∨ eb ∨ (ta ∧ sb) ∨
       ((tb ∨ (pb ∧ ta)) ∧ (sa ∨ (pa ∧ sb)))) := by
  grind

/-- The criterion is sufficient for ordinary balanced graph products.
No formal zero or whole-category nucleus is asserted by this theorem. -/
theorem graph_square_nucleus {α : Type} (a b : Graph α)
    (ha : Balanced a) (hb : Balanced b)
    (ca : a.sinks .identity ∨ ∀ u v, u ≠ .identity → v ≠ .identity →
      ¬ a.sources u → ¬ a.sinks v → a.edges u v)
    (cb : b.sinks .identity ∨ ∀ u v, u ≠ .identity → v ≠ .identity →
      ¬ b.sources u → ¬ b.sinks v → b.edges u v) :
    GraphLe ((a.mul a).mul (b.mul b)) ((a.mul b).mul (a.mul b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [graph_square_sinks, Graph.mul]
    grind
  · intro p
    simp only [graph_square_sources, Graph.mul]
    grind
  · intro u v h
    simp only [Graph.mul] at h ⊢
    by_cases hu : u = .identity
    · grind
    by_cases hv : v = .identity
    · grind
    have ca' : a.sinks .identity ∨ (¬ a.sources u → ¬ a.sinks v → a.edges u v) := by
      rcases ca with hca | hca
      · exact Or.inl hca
      · exact Or.inr (hca u v hu hv)
    have cb' : b.sinks .identity ∨ (¬ b.sources u → ¬ b.sinks v → b.edges u v) := by
      rcases cb with hcb | hcb
      · exact Or.inl hcb
      · exact Or.inr (hcb u v hu hv)
    unfold Balanced at ha hb
    grind

end GraphAlgebra
