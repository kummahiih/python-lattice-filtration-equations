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
