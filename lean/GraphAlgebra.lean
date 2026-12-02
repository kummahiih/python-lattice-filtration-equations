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
