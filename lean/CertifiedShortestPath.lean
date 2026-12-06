import OrthogonalComponents

/-! CVIII/CXXXVI: path certificates over supplied ordered additive costs.
The abstract order/addition laws are explicit. This is not a construction
of real radical sums, a proof of the comparator or a verification of
Dijkstra/A* queue execution. The certificate theorem is independent of
search order and works for finite walks, including repeated vertices. -/

namespace CertifiedShortestPath

structure CostLaws (C : Type) where
  zero : C
  add : C → C → C
  le : C → C → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  mono : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)

/-- A finite directed walk ending at a fixed goal, indexed by its
start vertex and total edge cost. -/
inductive Walk {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (goal : V) :
    V → C → Prop where
  | nil : Walk law edge weight goal goal law.zero
  | cons {u v : V} {c : C} : edge u v →
      Walk law edge weight goal v c →
      Walk law edge weight goal u (law.add (weight u v) c)

/-- Consistency telescopes along every finite permitted suffix. -/
theorem heuristic_lower {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (goal : V)
    (h : V → C)
    (consistent : ∀ u v, edge u v → law.le (h u) (law.add (weight u v) (h v)))
    (goalZero : h goal = law.zero)
    {u : V} {cost : C} (path : Walk law edge weight goal u cost) :
    law.le (h u) cost := by
  induction path with
  | nil =>
    rw [goalZero]
    exact law.refl _
  | @cons u v c huv tail ih =>
    exact law.trans (consistent u v huv) (law.mono (law.refl _) ih)

/-- Any walk starting in the settled set either remains there at
the next step or exits. The latter case uses the cut inequality and
the suffix heuristic bound, without requiring the suffix to avoid
the settled set. -/
theorem cut_lower {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (goal : V)
    (settled : V → Prop) (g h : V → C)
    (consistent : ∀ u v, edge u v → law.le (h u) (law.add (weight u v) (h v)))
    (goalZero : h goal = law.zero)
    (internal : ∀ u v, edge u v → settled u → settled v →
      law.le (g v) (law.add (g u) (weight u v)))
    (cutEdge : ∀ u v, edge u v → settled u → ¬ settled v →
      law.le (g goal) (law.add (law.add (g u) (weight u v)) (h v)))
    {u : V} {cost : C} (path : Walk law edge weight goal u cost) :
    settled u → law.le (g goal) (law.add (g u) cost) := by
  classical
  induction path with
  | nil =>
    intro _
    rw [law.add_zero]
    exact law.refl _
  | @cons u v c huv tail ih =>
    intro hu
    by_cases hv : settled v
    · have hstep := law.mono (internal u v huv hu hv) (law.refl c)
      rw [law.assoc] at hstep
      exact law.trans (ih hv) hstep
    · have suffix := heuristic_lower law edge weight goal h consistent goalZero tail
      have hstep := law.mono (law.refl (law.add (g u) (weight u v))) suffix
      have lower := law.trans (cutEdge u v huv hu hv) hstep
      rw [law.assoc (g u) (weight u v) c] at lower
      exact lower

/-- A feasible goal witness attains a lower bound for all walks.
No assumption about the queue, discovery order or simple paths. -/
theorem goal_optimal {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (start goal : V)
    (settled : V → Prop) (g h : V → C)
    (startSettled : settled start) (startZero : g start = law.zero)
    (consistent : ∀ u v, edge u v → law.le (h u) (law.add (weight u v) (h v)))
    (goalZero : h goal = law.zero)
    (internal : ∀ u v, edge u v → settled u → settled v →
      law.le (g v) (law.add (g u) (weight u v)))
    (cutEdge : ∀ u v, edge u v → settled u → ¬ settled v →
      law.le (g goal) (law.add (law.add (g u) (weight u v)) (h v)))
    (witness : Walk law edge weight goal start (g goal)) :
    Walk law edge weight goal start (g goal) ∧
      ∀ c, Walk law edge weight goal start c → law.le (g goal) c := by
  constructor
  · exact witness
  · intro c path
    have lower := cut_lower law edge weight goal settled g h consistent
      goalZero internal cutEdge path startSettled
    rw [startZero, law.zero_add] at lower
    exact lower

/-- Forward closure of the settled set prevents any permitted walk
from reaching a goal outside it. -/
theorem closed_walk {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (goal : V)
    (settled : V → Prop)
    (closed : ∀ u v, edge u v → settled u → settled v)
    {u : V} {cost : C} (path : Walk law edge weight goal u cost) :
    settled u → settled goal := by
  induction path with
  | nil => intro hu; exact hu
  | @cons u v c huv tail ih =>
    intro hu
    exact ih (closed u v huv hu)

theorem unreachable {V C : Type} (law : CostLaws C)
    (edge : V → V → Prop) (weight : V → V → C) (start goal : V)
    (settled : V → Prop) (hs : settled start) (ht : ¬ settled goal)
    (closed : ∀ u v, edge u v → settled u → settled v) :
    ∀ c, ¬ Walk law edge weight goal start c := by
  intro c path
  exact ht (closed_walk law edge weight goal settled closed path hs)

/-- An integer-cost instance of the abstract ordered additive laws.
This is not a denominator clearing of arbitrary irrational lengths. -/
def integerCosts : CostLaws Int where
  zero := 0
  add := (· + ·)
  le := (· ≤ ·)
  refl := by intro a; omega
  trans := by intro a b c hab hbc; omega
  assoc := by intro a b c; omega
  zero_add := by intro a; omega
  add_zero := by intro a; omega
  mono := by intro a b c d hab hcd; omega

/-- Integer component triangle bounds add up over any finite list.
A real component norm ledger and single-component edge identity
are external hypotheses of the geometric interpretation. -/
theorem component_sum_bound {I : Type} (indices : List I)
    (left edgeCost right : I → Int)
    (triangle : ∀ i, i ∈ indices → left i ≤ edgeCost i + right i) :
    OrthogonalComponents.sumTerms left indices ≤
      OrthogonalComponents.sumTerms edgeCost indices +
      OrthogonalComponents.sumTerms right indices := by
  induction indices with
  | nil => simp [OrthogonalComponents.sumTerms]
  | cons i rest ih =>
    have hi := triangle i (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun j hj => triangle j (List.mem_cons.mpr (Or.inr hj)))
    simp only [OrthogonalComponents.sumTerms]
    omega

theorem single_component_consistency {I V : Type} (indices : List I)
    (component : I → V → Int) (edgeCost : I → V → V → Int)
    (w : V → V → Int) (u v : V)
    (triangle : ∀ i, i ∈ indices →
      component i u ≤ edgeCost i u v + component i v)
    (edgeLedger : OrthogonalComponents.sumTerms (fun i => edgeCost i u v) indices = w u v) :
    OrthogonalComponents.sumTerms (fun i => component i u) indices ≤
      w u v + OrthogonalComponents.sumTerms (fun i => component i v) indices := by
  have hh := component_sum_bound indices (fun i => component i u)
    (fun i => edgeCost i u v) (fun i => component i v) triangle
  rw [edgeLedger] at hh
  exact hh

end CertifiedShortestPath
