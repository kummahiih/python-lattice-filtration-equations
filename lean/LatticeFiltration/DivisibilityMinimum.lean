import GraphAlgebra

/-! Positive category terms with ordinary groups, including optional I ports.
    Every product contributes at most one rectangle on ordinary labels.
    The lower bound concerns connections, independently of term parenthesization. -/
namespace DivisibilityMinimum
open GraphAlgebra

structure Rectangle where
  left : Nat → Prop
  right : Nat → Prop

def Rectangle.has (r : Rectangle) (i j : Nat) := r.left i ∧ r.right j

inductive Expr where
  | group (ports : Ports Nat)
  | plus (x y : Expr)
  | connect (x y : Expr)

def Expr.graph : Expr → Graph Nat
  | group p => (C p).graph
  | plus x y => x.graph.add y.graph
  | connect x y => x.graph.mul y.graph

def Expr.products : Expr → Nat
  | group _ => 0
  | plus x y => x.products + y.products
  | connect x y => x.products + y.products + 1

def Expr.rectangles : Expr → List Rectangle
  | group _ => []
  | plus x y => x.rectangles ++ y.rectangles
  | connect x y => (x.rectangles ++ y.rectangles) ++
      [⟨fun i => x.graph.sources (.atom i), fun j => y.graph.sinks (.atom j)⟩]

theorem length_eq (x : Expr) : x.rectangles.length = x.products := by
  induction x <;> simp_all [Expr.rectangles, Expr.products, Nat.add_assoc]

theorem rectangle_semantics (x : Expr) (i j : Nat) :
    x.graph.edges (.atom i) (.atom j) ↔ ∃ r ∈ x.rectangles, r.has i j := by
  induction x with
  | group p => simp [Expr.graph, C, emptyEdges, Expr.rectangles]
  | plus a b ha hb =>
    simp [Expr.graph, Graph.add, ha, hb, Expr.rectangles, or_and_right, exists_or]
  | connect a b ha hb =>
    simp [Expr.graph, Graph.mul, ha, hb, Expr.rectangles, or_and_right, exists_or,
      Rectangle.has]

abbrev Edge := Nat × Nat

private theorem remove_one (w : List Edge) (p : Edge → Bool)
    (h : w.Pairwise (fun a b => ¬ (p a = true ∧ p b = true))) :
    w.length ≤ (w.filter (fun a => !p a)).length + 1 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    cases hp : p a with
    | false =>
      have := ih h.2
      simp [hp]
      omega
    | true =>
      have he : t.filter (fun b => !p b) = t := by
        apply List.filter_eq_self.mpr
        intro b hb
        have := h.1 b hb
        simp_all
      simp [hp, he]

def apart (E : Nat → Nat → Prop) (a b : Edge) : Prop :=
  ¬ (E a.1 b.2 ∧ E b.1 a.2)

/-- A family of pairwise incompatible arcs is a lower bound for any cover. -/
theorem packing (E : Nat → Nat → Prop) (boxes : List Rectangle)
    (inside : ∀ r ∈ boxes, ∀ i j, r.has i j → E i j)
    (w : List Edge) (hw : w.Pairwise (apart E))
    (cover : ∀ a ∈ w, ∃ r ∈ boxes, r.has a.1 a.2) : w.length ≤ boxes.length := by
  classical
  induction boxes generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons a t =>
      have bad := cover a (by simp)
      simp at bad
  | cons r rs ih =>
    let p : Edge → Bool := fun a => decide (r.has a.1 a.2)
    have h : w.Pairwise (fun a b => ¬ (p a = true ∧ p b = true)) := by
      apply hw.imp
      intro a b hab
      simp only [p, decide_eq_true_eq]
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
      have ok := inside r (by simp)
      exact hab ⟨ok _ _ ⟨a₁,b₂⟩, ok _ _ ⟨b₁,a₂⟩⟩
    have step := ih (fun s hs => inside s (by simp [hs])) _
      (hw.filter (fun a => !p a)) (by
        intro a ha
        simp only [List.mem_filter, Bool.not_eq_true', p, decide_eq_false_iff_not] at ha
        obtain ⟨s, hs, hsa⟩ := cover a ha.1
        rcases List.mem_cons.mp hs with eq | mem
        · subst s
          exact (ha.2 hsa).elim
        · exact ⟨s,mem,hsa⟩)
    have := remove_one w p h
    simp only [List.length_cons]
    omega

def upward (n i j : Nat) := 0 < i ∧ i < j ∧ j ≤ n ∧ i ∣ j

/-- In the one-way graph the arcs (i,2*i) force different products. -/
theorem upward_lower (n : Nat) (x : Expr)
    (correct : ∀ i j, x.graph.edges (.atom i) (.atom j) ↔ upward n i j) :
    n/2 ≤ x.products := by
  let w := (List.range (n/2)).map (fun i => (i+1, 2*(i+1)))
  have hw : w.Pairwise (apart (upward n)) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro a b hab
    rintro ⟨_,⟨_,hlt,_,hd⟩⟩
    have h : b+1 < 2*(a+1) := hlt
    have d : b+1 ∣ 2*(a+1) := hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)
    omega
  have eq (i j : Nat) := (correct i j).symm.trans (rectangle_semantics x i j)
  have h := packing (upward n) x.rectangles
    (fun r hr i j hij => (eq i j).mpr ⟨r, hr, hij⟩) w hw (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hi
      apply (eq _ _).mp
      change upward n (i+1) (2*(i+1))
      exact ⟨by omega, by omega, by omega, Nat.dvd_mul_left _ _⟩)
  simpa [w, length_eq] using h

def adjacent (i j : Nat) : Bool :=
  decide (0 < i ∧ i ≤ 12 ∧ 0 < j ∧ j ≤ 12 ∧ i ≠ j ∧ (i ∣ j ∨ j ∣ i))

def witnesses : List Edge :=
  [(1,7),(7,1),(3,9),(5,10),(9,3),(10,5),(2,8),(8,2),(6,12),(12,6)]

def target (i j : Nat) := adjacent i j = true

theorem incompatible : witnesses.Pairwise (apart target) := by
  unfold apart target witnesses
  decide +kernel

theorem witnesses_present : ∀ a ∈ witnesses, target a.1 a.2 := by
  unfold target witnesses
  decide +kernel

theorem minimum_connections (x : Expr)
    (correct : ∀ i j, x.graph.edges (.atom i) (.atom j) ↔ target i j) :
    10 ≤ x.products := by
  have eq (i j : Nat) := (correct i j).symm.trans (rectangle_semantics x i j)
  have h := packing target x.rectangles
    (fun r hr i j hij => (eq i j).mpr ⟨r,hr,hij⟩)
    witnesses incompatible (fun a ha => (eq _ _).mp (witnesses_present a ha))
  rw [← length_eq]
  exact h


/-- The non-hub leaves are exactly the primes in the upper half.
    Primality is stated directly using positive divisors. -/
theorem leaf_iff {n i : Nat} (hi : 1 < i) (hin : i ≤ n) :
    (∀ j, 0 < j → j ≤ n → j ≠ i → (i ∣ j ∨ j ∣ i) → j = 1) ↔
    n < 2*i ∧ ∀ j, j ∣ i → j = 1 ∨ j = i := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro ht
      have := h (2*i) (by omega) (by omega) (by omega) (Or.inl (Nat.dvd_mul_left i 2))
      omega
    · intro j hd
      by_cases hj : j = i
      · exact Or.inr hj
      have hpos : 0 < j := by
        cases j with
        | zero => simp at hd; omega
        | succ _ => omega
      exact Or.inl (h j hpos (Nat.le_trans (Nat.le_of_dvd (by omega) hd) hin) hj (Or.inr hd))
  · rintro ⟨ht,h⟩ j hj hjn hne (d|d)
    · exact (hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega))).elim
    · exact (h j d).resolve_right hne

def group (s : List Nat) : Expr :=
  .group (fun p => match p with
    | .atom i => i ∈ s
    | _ => False)

def hub : Expr := .group (fun p => p = .atom 1 ∨ p = .identity)

def both (a b : List Nat) : Expr :=
  .connect (.connect (group a) (group b)) (group a)

def middle : Expr :=
  .plus (.plus (both [3] [6,9,12]) (both [10] [2,5]))
    (.plus (both [8,12] [2,4]) (.plus (both [4,6] [2,12]) (group [2,5,7,9,11])))

def compact : Expr := .connect (.connect hub middle) hub

theorem upper_count : compact.products = 10 := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 4096 in
theorem upper_frame : ∀ i j : Fin 13,
    compact.graph.edges (.atom i.val) (.atom j.val) ↔ target i.val j.val := by
  intro i j
  simp [compact, middle, hub, both, group, Expr.graph, C, Graph.mul, Graph.add,
    emptyEdges, target, adjacent]
  revert i j
  decide +kernel

theorem upper_arcs (i j : Nat) :
    compact.graph.edges (.atom i) (.atom j) ↔ target i j := by
  by_cases h : i ≤ 12 ∧ j ≤ 12
  · exact upper_frame ⟨i, by omega⟩ ⟨j, by omega⟩
  · have far : 12 < i ∨ 12 < j := by omega
    rcases far with far | far <;>
      simp [compact, middle, hub, both, group, Expr.graph, C,
        Graph.mul, Graph.add, emptyEdges, target, adjacent] <;> grind (splits := 64)

theorem optimal (x : Expr)
    (correct : ∀ i j, x.graph.edges (.atom i) (.atom j) ↔ target i j) :
    compact.products ≤ x.products := by
  rw [upper_count]
  exact minimum_connections x correct

theorem upper_boundary (p : Port Nat) :
    (compact.graph.sinks p ↔ ∃ i, 1 ≤ i ∧ i ≤ 12 ∧ p = .atom i) ∧
    (compact.graph.sources p ↔ ∃ i, 1 ≤ i ∧ i ≤ 12 ∧ p = .atom i) := by
  cases p <;> simp [compact, middle, hub, both, group, Expr.graph, C,
    Graph.mul, Graph.add] <;> omega

end DivisibilityMinimum
