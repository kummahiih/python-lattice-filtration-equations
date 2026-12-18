import GraphAlgebra

/-! Exact solutions of H * X * H in the balanced ordinary graph model.
    Chapter CLXXXV uses the repository's
    Graph.mul, GraphLe, left/right caps and context equality. -/
namespace HubEquation

open GraphAlgebra
variable {α : Type}

theorem two_caps (h x w : Graph α) :
    GraphLe ((h.mul x).mul h) w ↔
    leftConstant h w ∧ rightConstant h (leftCap h w) ∧
    GraphLe x (rightCap h (leftCap h w)) := by
  rw [graph_left_cap, graph_right_cap]

abbrev Rel (α : Type) := α → α → Prop
def ports (s : α → Prop) (p : Prop) : Ports α
  | .atom i => s i
  | .identity => p
  | .zero => False

def ordinaryEdges (e : Rel α) : Edges α
  | .atom i, .atom j => e i j
  | _, _ => False

def state (s t : α → Prop) (e : Rel α) (p : Prop) : Graph α :=
  ⟨ports s p, ports t p, ordinaryEdges e⟩

def full (w : Rel α) : Graph α := state (fun _ => True) (fun _ => True) w False

def hub (a : α → Prop) : Graph α := (C (ports a True)).graph
def surround (a : α → Prop) (x : Graph α) := ((hub a).mul x).mul (hub a)

def crosses (a : α → Prop) (i j : α) := (a i ∧ ¬ a j) ∨ (¬ a i ∧ a j)
def completeCut (a : α → Prop) (w : Rel α) := ∀ i j, crosses a i j → w i j
def independent (a : α → Prop) (w : Rel α) := ∀ i j, a i → a j → ¬w i j

theorem surround_formula (a s t : α → Prop) (e : Rel α) (p : Prop) :
    surround a (state s t e p) =
      state (fun i => a i ∨ s i) (fun i => a i ∨ t i)
        (fun i j => e i j ∨ (a i ∧ s j) ∨ (t i ∧ a j) ∨ (p ∧ a i ∧ a j)) p := by
  apply graph_ext
  · intro u; cases u <;> simp [surround, hub, C, Graph.mul, state, ports] <;> grind
  · intro u; cases u <;> simp [surround, hub, C, Graph.mul, state, ports] <;> grind
  · intro u v; cases u <;> cases v <;>
      simp [surround, hub, C, Graph.mul, state, ports, emptyEdges, ordinaryEdges] <;> grind

/-- All solutions, with no syntactic normal form imposed on the middle. -/
theorem interval (a s t : α → Prop) (e w : Rel α) (p : Prop)
    (loopless : ∀ i, ¬w i i) :
    surround a (state s t e p) = full w ↔
      (∀ i, s i ↔ ¬a i) ∧ (∀ i, t i ↔ ¬a i) ∧ ¬p ∧ completeCut a w ∧
      (∀ i j, w i j → ¬crosses a i j → e i j) ∧ (∀ i j, e i j → w i j) := by
  rw [surround_formula]
  constructor
  · intro eq
    have left (i : α) : a i ∨ s i := by
      have h := congrArg (fun g => g.sinks (.atom i)) eq
      simpa [state, full, ports] using h
    have right (i : α) : a i ∨ t i := by
      have h := congrArg (fun g => g.sources (.atom i)) eq
      simpa [state, full, ports] using h
    have hp : ¬p := by
      have h := congrArg (fun g => g.sinks .identity) eq
      simpa [state, full, ports] using h
    have rel (i j : α) :
        (e i j ∨ (a i ∧ s j) ∨ (t i ∧ a j) ∨ (p ∧ a i ∧ a j)) ↔ w i j := by
      exact Iff.of_eq (congrArg (fun g => g.edges (.atom i) (.atom j)) eq)
    have hs (i : α) : s i ↔ ¬a i := by
      have := left i
      have := rel i i
      have := loopless i
      grind
    have ht (i : α) : t i ↔ ¬a i := by
      have := right i
      have := rel i i
      have := loopless i
      grind
    refine ⟨hs, ht, hp, ?_, ?_, ?_⟩
    · intro i j
      simp only [crosses, ← rel, hs, ht]
      grind
    · intro i j
      simp only [crosses, ← rel, hs, ht]
      grind
    · intro i j h
      exact (rel i j).mp (.inl h)
  · rintro ⟨hs, ht, hp, hc, lo, hi⟩
    apply graph_ext
    · intro u; cases u <;> simp [state, full, ports, hs, hp] <;> grind
    · intro u; cases u <;> simp [state, full, ports, ht, hp] <;> grind
    · intro u v; cases u <;> cases v <;> simp [state, full, ordinaryEdges, hs, ht, hp]
      unfold completeCut crosses at hc
      unfold crosses at lo
      grind


/-- The subgraph with all ports on the complement, including isolated labels. -/
def core (a : α → Prop) (w : Rel α) :=
  state (fun i => ¬a i) (fun i => ¬a i)
    (fun i j => w i j ∧ ¬a i ∧ ¬a j) False

theorem restore (a : α → Prop) (w : Rel α) (hl : ∀ i, ¬w i i)
    (hc : completeCut a w) (hi : independent a w) :
    surround a (core a w) = full w := by
  apply (interval _ _ _ _ _ _ hl).mpr
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, id, hc, ?_, fun _ _ h => h.1⟩
  intro i j
  have := hi i j
  unfold crosses
  grind

/-- Deletion applies simultaneously to the two interfaces and to both ends of each arc. -/
def cut (keep : Port α → Bool) (x : Graph α) : Graph α :=
  ⟨fun i => x.sinks i ∧ keep i, fun i => x.sources i ∧ keep i,
   fun i j => x.edges i j ∧ keep i ∧ keep j⟩

theorem cut_add (k : Port α → Bool) (x y : Graph α) :
    cut k (x.add y) = (cut k x).add (cut k y) := by
  apply graph_ext
  · intro i; simp [cut, Graph.add]; grind
  · intro i; simp [cut, Graph.add]; grind
  · intro i j; simp [cut, Graph.add]; grind

theorem cut_mul (k : Port α → Bool) (hk : k .identity = true) (x y : Graph α) :
    cut k (x.mul y) = (cut k x).mul (cut k y) := by
  apply graph_ext
  · intro i; simp [cut, Graph.mul, hk]; grind
  · intro i; simp [cut, Graph.mul, hk]; grind
  · intro i j; simp [cut, Graph.mul]; grind

/-- List syntax, so the cost includes every listed item even when labels repeat. -/
inductive Tree (α : Type)
  | group (items : List (Port α))
  | plus (x y : Tree α)
  | connect (x y : Tree α)

def Tree.eval : Tree α → Graph α
  | .group l => (C (fun i => i ∈ l)).graph
  | .plus x y => x.eval.add y.eval
  | .connect x y => x.eval.mul y.eval

def Tree.cost : Tree α → Nat
  | .group l => max 1 l.length
  | .plus x y => x.cost + y.cost + 1
  | .connect x y => x.cost + y.cost + 1

def Tree.trim (k : Port α → Bool) : Tree α → Tree α
  | .group l => .group (l.filter k)
  | .plus x y => .plus (x.trim k) (y.trim k)
  | .connect x y => .connect (x.trim k) (y.trim k)

theorem Tree.trim_eval (k : Port α → Bool) (hk : k .identity = true) (x : Tree α) :
    (x.trim k).eval = cut k x.eval := by
  induction x with
  | group l =>
    apply graph_ext
    · intro i; simp [trim, eval, C, cut]
    · intro i; simp [trim, eval, C, cut]
    · intro i j; simp [trim, eval, C, cut, emptyEdges]
  | plus _ _ ih jh => simp [trim, eval, ih, jh, cut_add]
  | connect _ _ ih jh => simp [trim, eval, ih, jh, cut_mul k hk]

theorem Tree.trim_cost (k : Port α → Bool) (x : Tree α) :
    (x.trim k).cost ≤ x.cost := by
  induction x with
  | group l =>
    have : (l.filter k).length ≤ l.length := List.length_filter_le _ _
    simp only [trim, cost]
    omega
  | plus _ _ ih jh | connect _ _ ih jh => simp only [trim, cost]; omega


theorem cut_le (k : Port α → Bool) (x : Graph α) : GraphLe (cut k x) x :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ _ h => h.1⟩

/-- Inclusion of states supported on the selected labels is left adjoint to restriction. -/
theorem adjunction (k : Port α → Bool) (x y : Graph α) (hx : cut k x = x) :
    GraphLe x y ↔ GraphLe x (cut k y) := by
  constructor
  · intro h
    rw [← hx]
    obtain ⟨hl,hr,he⟩ := h
    exact ⟨fun i a => ⟨hl i a.1, a.2⟩, fun j a => ⟨hr j a.1, a.2⟩,
      fun i j a => ⟨he i j a.1, a.2⟩⟩
  · rintro ⟨hl,hr,he⟩
    exact ⟨fun i a => (hl i a).1, fun j a => (hr j a).1, fun i j a => (he i j a).1⟩

theorem cut_unit (k : Port α → Bool) (hk : k .identity = true) :
    cut k passUnit = passUnit := by
  apply graph_ext
  · intro u; cases u <;> simp [cut, passUnit, C, hk]
  · intro u; cases u <;> simp [cut, passUnit, C, hk]
  · intro i j; simp [cut, passUnit, C, emptyEdges]

theorem cut_hub (a : α → Prop) (k : Port α → Bool) (hk : k .identity = true)
    (ha : ∀ i, k (.atom i) = true ↔ ¬a i) : cut k (hub a) = passUnit := by
  apply graph_ext
  · intro u; cases u <;> simp [cut, hub, passUnit, C, ports, ha, hk]
  · intro u; cases u <;> simp [cut, hub, passUnit, C, ports, ha, hk]
  · intro i j; simp [cut, hub, passUnit, C, emptyEdges]

theorem cut_full (a : α → Prop) (w : Rel α) (k : Port α → Bool)
    (ha : ∀ i, k (.atom i) = true ↔ ¬a i) : cut k (full w) = core a w := by
  apply graph_ext
  · intro u; cases u <;> simp [cut, full, core, state, ports, ha]
  · intro u; cases u <;> simp [cut, full, core, state, ports, ha]
  · intro i j; cases i <;> cases j <;> simp [cut, full, core, state, ordinaryEdges, ha]

/-- Every solution contracts to the same core, even before imposing looplessness. -/
theorem recover_core (a : α → Prop) (x : Graph α) (w : Rel α)
    (eq : surround a x = full w) (k : Port α → Bool)
    (hk : k .identity = true) (ha : ∀ i, k (.atom i) = true ↔ ¬a i) :
    cut k x = core a w := by
  have h := congrArg (cut k) eq
  unfold surround at h
  rwa [cut_mul k hk, cut_mul k hk, cut_hub a k hk ha, passUnit_left, passUnit_right,
    cut_full a w k ha] at h

def arm (v : α) : Tree α := .group [.atom v, .identity]
def wrap (v : α) (x : Tree α) := Tree.connect (.connect (arm v) x) (arm v)

theorem arm_eval (v : α) : (arm v).eval = hub (· = v) := by
  apply graph_ext
  · intro u; cases u <;> simp [arm, Tree.eval, C, hub, ports]
  · intro u; cases u <;> simp [arm, Tree.eval, C, hub, ports]
  · intro i j; simp [arm, Tree.eval, C, hub, emptyEdges]

theorem wrap_eval (v : α) (x : Tree α) :
    (wrap v x).eval = surround (· = v) x.eval := by
  simp [wrap, Tree.eval, arm_eval, surround]

theorem wrap_cost (v : α) (x : Tree α) : (wrap v x).cost = x.cost + 6 := by
  simp [wrap, arm, Tree.cost]
  omega

/-- Exact budget equivalence, for arbitrary nested positive middles.
The two outer factors are fixed. Every candidate middle can be trimmed. -/
theorem budget (v : α) (w : Rel α) (hl : ∀ i, ¬w i i) (hc : completeCut (· = v) w)
    (b : Nat) :
    (∃ x : Tree α, (wrap v x).eval = full w ∧ (wrap v x).cost ≤ b) ↔
    (∃ y : Tree α, y.eval = core (· = v) w ∧ y.cost + 6 ≤ b) := by
  classical
  constructor
  · rintro ⟨x, eq, price⟩
    rw [wrap_eval] at eq
    rw [wrap_cost] at price
    let k : Port α → Bool := fun u => decide (u ≠ .atom v)
    have hk : k .identity = true := by simp [k]
    have ha (i : α) : k (.atom i) = true ↔ i ≠ v := by simp [k]
    refine ⟨x.trim k, ?_, ?_⟩
    · rw [Tree.trim_eval k hk]
      exact recover_core _ _ _ eq k hk ha
    · have := x.trim_cost k
      omega
  · rintro ⟨y, eq, price⟩
    refine ⟨y, ?_, by rwa [wrap_cost]⟩
    rw [wrap_eval, eq]
    apply restore _ _ hl hc
    rintro i j rfl rfl
    exact hl _


/-- With one unused label, the arcs of one context recover all four state fields. -/
def fresh (v : α) (s t : α → Prop) (e : Rel α) :=
  ¬s v ∧ ¬t v ∧ (∀ i, ¬e v i) ∧ (∀ i, ¬e i v)

def observed (v : α) (x : Graph α) (i j : α) :=
  (surround (· = v) x).edges (.atom i) (.atom j)

theorem read_marker [DecidableEq α] (v : α) (s t : α → Prop) (e : Rel α) (p : Prop)
    (hf : fresh v s t e) (i j : α) :
    observed v (state s t e p) i j ↔
      if i = v then (if j = v then p else s j)
      else (if j = v then t i else e i j) := by
  classical
  unfold observed
  rw [surround_formula]
  simp only [state, ordinaryEdges]
  unfold fresh at hf
  split <;> split <;> grind

theorem single_test [DecidableEq α] (v : α) (s t a b : α → Prop) (e f : Rel α) (p q : Prop)
    (h : fresh v s t e) (k : fresh v a b f) :
    (∀ i j, observed v (state s t e p) i j ↔ observed v (state a b f q) i j) ↔
    state s t e p = state a b f q := by
  constructor
  · intro test
    simp only [read_marker v s t e p h, read_marker v a b f q k] at test
    have pe : p ↔ q := by simpa using test v v
    unfold fresh at h k
    apply graph_ext
    · intro u; cases u with
      | identity => exact pe
      | zero => exact Iff.rfl
      | atom i =>
        change s i ↔ a i
        by_cases hi : i = v
        · grind
        · simpa [hi] using test v i
    · intro u; cases u with
      | identity => exact pe
      | zero => exact Iff.rfl
      | atom i =>
        change t i ↔ b i
        by_cases hi : i = v
        · grind
        · simpa [hi] using test i v
    · intro u w; cases u <;> cases w <;> simp only [state, ordinaryEdges, iff_self]
      rename_i i j
      by_cases hi : i = v
      · grind
      by_cases hj : j = v
      · grind
      simpa [hi, hj] using test i j
  · intro eq i j
    rw [eq]

end HubEquation
