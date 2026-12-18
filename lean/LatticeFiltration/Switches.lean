import LatticeFiltration.DivisibilityMinimum

/-! Two undirected degree-preserving switches of the twelve-label sieve.
    Product lower bounds cover every positive term, including nested products.
    Upper bounds check both interfaces and all ordinary edges. -/
namespace Switches
open GraphAlgebra DivisibilityMinimum

def pairAt (a b i j : Nat) : Bool := (i == a && j == b) || (i == b && j == a)

def low (i j : Nat) : Bool :=
  (adjacent i j && !(pairAt 3 12 i j || pairAt 5 10 i j)) ||
    pairAt 3 5 i j || pairAt 10 12 i j

def high (i j : Nat) : Bool :=
  (adjacent i j && !(pairAt 2 4 i j || pairAt 3 9 i j)) ||
    pairAt 2 3 i j || pairAt 4 9 i j

def degree (g : Nat → Nat → Bool) (i : Nat) :=
  ((List.range 13).filter (g i)).length

theorem same_degrees : ∀ i : Fin 13,
    degree low i.val = degree adjacent i.val ∧
    degree high i.val = degree adjacent i.val := by
  decide +kernel

theorem same_powers (i : Fin 13) (r : Nat) :
    (degree low i.val)^r = (degree adjacent i.val)^r ∧
    (degree high i.val)^r = (degree adjacent i.val)^r := by
  rw [(same_degrees i).1, (same_degrees i).2]
  exact ⟨rfl,rfl⟩

def exactArcs (g : Nat → Nat → Bool) (x : Expr) :=
  ∀ i j, x.graph.edges (.atom i) (.atom j) ↔ g i j = true

theorem lower (g : Nat → Nat → Bool) (x : Expr) (correct : exactArcs g x)
    (w : List Edge) (hw : w.Pairwise (apart (fun i j => g i j = true)))
    (present : ∀ a ∈ w, g a.1 a.2 = true) : w.length ≤ x.products := by
  have eq (i j : Nat) := (correct i j).symm.trans (rectangle_semantics x i j)
  have h := packing (fun i j => g i j = true) x.rectangles
    (fun r hr i j hij => (eq i j).mpr ⟨r, hr, hij⟩)
    w hw (fun a ha => (eq _ _).mp (present a ha))
  rwa [length_eq] at h

def eight : List Edge :=
  [(12,10),(11,1),(10,12),(9,3),(8,4),(4,8),(3,9),(1,11)]

def eleven : List Edge :=
  [(12,6),(11,1),(10,5),(9,4),(8,2),(6,3),(5,10),(4,9),(3,12),(2,8),(1,11)]

theorem low_lower (x : Expr) (h : exactArcs low x) : 8 ≤ x.products :=
  lower low x h eight (by unfold eight apart; decide +kernel)
    (by unfold eight; decide +kernel)

theorem high_lower (x : Expr) (h : exactArcs high x) : 11 ≤ x.products :=
  lower high x h eleven (by unfold eleven apart; decide +kernel)
    (by unfold eleven; decide +kernel)

def allPorts := group [2,3,4,5,6,7,8,9,10,11,12]
def box (s t : List Nat) := Expr.connect (group s) (group t)

def cheap : Expr :=
  .connect (.connect hub
    (.plus allPorts
     (.plus (both [3] [5,6,9])
      (.plus (both [2,4] [8,12]) (both [2,12] [4,6,10]))))) hub

def dear : Expr :=
  .connect (.connect hub
    (.plus allPorts
     (.plus (.plus (both [4] [8,9,12]) (both [2,5] [10]))
      (.plus (.plus (box [2] [3,6,8,12]) (box [8,12] [2,4]))
       (.plus (box [3] [2,6,12])
        (.plus (box [6] [2,3,12]) (box [12] [2,3,4,6]))))))) hub

theorem prices : cheap.products = 8 ∧ dear.products = 11 := ⟨rfl,rfl⟩

def exposed (x : Expr) :=
  ∀ p : Port Nat,
    (x.graph.sinks p ↔ ∃ i, 1 ≤ i ∧ i ≤ 12 ∧ p = .atom i) ∧
    (x.graph.sources p ↔ ∃ i, 1 ≤ i ∧ i ≤ 12 ∧ p = .atom i)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

theorem low_frame : ∀ i j : Fin 13,
    cheap.graph.edges (.atom i.val) (.atom j.val) ↔ low i.val j.val = true := by
  simp [cheap, allPorts, hub, both, group, Expr.graph, C, Graph.mul, Graph.add,
    emptyEdges]
  decide +kernel

theorem high_frame : ∀ i j : Fin 13,
    dear.graph.edges (.atom i.val) (.atom j.val) ↔ high i.val j.val = true := by
  simp [dear, allPorts, hub, box, both, group, Expr.graph, C, Graph.mul, Graph.add,
    emptyEdges]
  decide +kernel

theorem cheap_works : exactArcs low cheap := by
  intro i j
  by_cases h : i ≤ 12 ∧ j ≤ 12
  · exact low_frame ⟨i, by omega⟩ ⟨j, by omega⟩
  have far : 12 < i ∨ 12 < j := by omega
  rcases far with far | far <;>
    simp [cheap, allPorts, hub, both, group, Expr.graph, C, Graph.mul, Graph.add,
      emptyEdges, low, adjacent, pairAt] <;> grind (splits := 64)

theorem dear_works : exactArcs high dear := by
  intro i j
  by_cases h : i ≤ 12 ∧ j ≤ 12
  · exact high_frame ⟨i, by omega⟩ ⟨j, by omega⟩
  have far : 12 < i ∨ 12 < j := by omega
  rcases far with far | far <;>
    simp [dear, allPorts, hub, both, box, group, Expr.graph, C, Graph.mul, Graph.add,
      emptyEdges, high, adjacent, pairAt] <;> grind (splits := 64)

theorem cheap_ports : exposed cheap := by
  intro p
  cases p <;> simp [cheap, allPorts, hub, both, group, Expr.graph, C, Graph.mul, Graph.add] <;> omega

theorem dear_ports : exposed dear := by
  intro p
  cases p <;> simp [dear, allPorts, hub, box, both, group, Expr.graph, C, Graph.mul, Graph.add] <;> omega

theorem optima :
    (exactArcs low cheap ∧ exposed cheap ∧ cheap.products = 8 ∧
      ∀ x, exactArcs low x → 8 ≤ x.products) ∧
    (exactArcs high dear ∧ exposed dear ∧ dear.products = 11 ∧
      ∀ x, exactArcs high x → 11 ≤ x.products) :=
  ⟨⟨cheap_works, cheap_ports, prices.1, low_lower⟩,
   ⟨dear_works, dear_ports, prices.2, high_lower⟩⟩

end Switches
