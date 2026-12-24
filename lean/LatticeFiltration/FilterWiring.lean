import GraphAlgebra
import LatticeFiltration.FilterEquations

/-!
DSP II. Interpret the actual five labels of a feedback term in GraphAlgebra.
The connector records edges. A second, explicit semantics adds the signals
of distinct predecessors and applies the vertex law, with zero delay seed.
-/
namespace LatticeFiltration.FilterWiring
open GraphAlgebra LatticeFiltration.FilterEquations

inductive Node where
  | x | drive | y | delay | loop
  deriving DecidableEq
open Node

def one (v : Node) : Ports Node := fun p => p = .atom v

def atom (v : Node) := C (one v)

def joinExpanded := add (mul (atom loop) (atom y)) (mul (atom drive) (atom y))

def joinFactored := mul (C (fun p => one loop p ∨ one drive p)) (atom y)

/-- The subterm for which we ask the upstream rewrite search for a route. -/
theorem factor : contextEq joinExpanded joinFactored := by
  have he : joinExpanded.graph = joinFactored.graph := by
    apply graph_ext <;>
      simp [joinExpanded, joinFactored, atom, one, C, mul, add, ordinary,
        Graph.mul, Graph.add, emptyEdges] <;> grind
  exact congrArg ordinary he

def close (j : Term Node) : Term Node :=
  repair (add (add (mul (atom x) (atom drive))
                   (mul (mul (atom y) (atom delay)) (atom loop))) j)
         (one x) (one y)

theorem close_factor : contextEq (close joinExpanded) (close joinFactored) :=
  congrArg close factor

theorem interfaces (j : Term Node) (p : Port Node) :
    ((close j).graph.sinks p ↔ p = .atom x) ∧
    ((close j).graph.sources p ↔ p = .atom y) :=
  ⟨repair_sinks .., repair_sources ..⟩

theorem wiring (u v : Node) :
    (close joinFactored).graph.edges (.atom u) (.atom v) ↔
      (u = x ∧ v = drive) ∨ (u = y ∧ v = delay) ∨ (u = delay ∧ v = loop) ∨
      ((u = loop ∨ u = drive) ∧ v = y) := by
  simp [close, repair_edges, joinFactored, atom, one, C, mul, add, ordinary,
    Graph.mul, Graph.add, emptyEdges]
  <;> grind

/-- Each predecessor contributes at most once. -/
noncomputable def incoming (t : Term Node) (w : Node → Signal) (v : Node) : Signal :=
  fun i => by
    classical
    let read := fun u => if t.graph.edges (.atom u) (.atom v) then w u i else 0
    exact read x + read drive + read y + read delay + read loop

def Emits (t : Term Node) (a b : Rat) (input output : Signal) : Prop :=
  ∃ w : Node → Signal, w x = input ∧ w y = output ∧
    w drive = (fun i => b * incoming t w drive i) ∧
    w delay = lag 1 (incoming t w delay) ∧
    w loop = (fun i => a * incoming t w loop i) ∧
    w y = incoming t w y

private theorem reads (w : Node → Signal) :
    incoming (close joinFactored) w drive = w x ∧
    incoming (close joinFactored) w delay = w y ∧
    incoming (close joinFactored) w loop = w delay ∧
    incoming (close joinFactored) w y = (fun i => w drive i + w loop i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;>
    simp [incoming, wiring, Rat.add_zero, Rat.zero_add]

private theorem scale_delay (a : Rat) (z : Signal) :
    (fun i => a * lag 1 z i) = lag a z := by
  funext i
  cases i <;> simp [lag, Rat.one_mul, Rat.mul_zero]

/-- Eliminate all internal vertices, in both directions. -/
theorem eliminate (a b : Rat) (input output : Signal) :
    Emits (close joinFactored) a b input output ↔
      feedback a (fun i => b * input i) output = output := by
  constructor
  · rintro ⟨w, hx, hy, hd, hz, hl, ho⟩
    obtain ⟨rd, rz, rl, ro⟩ := reads w
    rw [rd, hx] at hd
    rw [rz, hy] at hz
    rw [rl, hz, scale_delay] at hl
    rw [ro, hy, hd, hl] at ho
    exact ho.symm
  · intro h
    let w : Node → Signal
      | x => input
      | drive => fun i => b * input i
      | y => output
      | delay => lag 1 output
      | loop => lag a output
    obtain ⟨rd, rz, rl, ro⟩ := reads w
    refine ⟨w, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [rd]
    · rw [rz]
    · rw [rl]
      exact (scale_delay a output).symm
    · rw [ro]
      exact h.symm

/-- Certificate for retrieving a signal solution from either spelling. -/
theorem solve (j : Term Node) (hj : contextEq j joinFactored) (a b : Rat)
    (input output : Signal) :
    Emits (close j) a b input output ↔
      output = solution (feedback a (fun i => b * input i)) (fun _ => 0) := by
  unfold contextEq at hj
  rw [hj, eliminate]
  have hg := feedback_guarded a (fun i => b * input i)
  constructor
  · exact unique hg _ output
  · intro he
    rw [he]
    exact fixed hg _

end LatticeFiltration.FilterWiring
