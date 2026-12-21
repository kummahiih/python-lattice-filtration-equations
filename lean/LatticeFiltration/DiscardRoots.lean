import Std.Tactic

/-!
Ordinary graph triples for a fixed connector. The left ports are the
Python sinks and the right ports are its sources. All labels are ordinary.
There are no pass-through identity ports or special dispatch tags here.
Empty means empty graph data, without any assertion about literal O.
-/
namespace LatticeFiltration.DiscardRoots

structure Graph (α : Type) where
  left : α → Prop
  right : α → Prop
  edge : α → α → Prop

variable {α : Type}

def empty : Graph α := ⟨fun _ => False, fun _ => False, fun _ _ => False⟩

def flat (p : α → Prop) : Graph α := ⟨p, p, fun _ _ => False⟩

def merge (x a : Graph α) : Graph α :=
  ⟨fun u => x.left u ∨ a.left u, fun u => x.right u ∨ a.right u,
   fun u v => x.edge u v ∨ a.edge u v⟩

def discard (x a : Graph α) : Graph α :=
  ⟨fun u => x.left u ∧ ¬ a.left u, fun u => x.right u ∧ ¬ a.right u,
   fun u v => x.edge u v ∧ ¬ a.edge u v⟩

def connect (x y : Graph α) : Graph α :=
  ⟨x.left, y.right,
   fun u v => x.edge u v ∨ y.edge u v ∨ (x.right u ∧ y.left v)⟩

def noEdges (x : Graph α) : Prop := ∀ u v, ¬ x.edge u v

def closePorts (x : Graph α) : Graph α := connect (connect empty x) empty

theorem seal_data (x : Graph α) :
    closePorts x = ⟨fun _ => False, fun _ => False, x.edge⟩ := by
  simp [closePorts, connect, empty]

private theorem same_graph {x y : Graph α}
    (l : x.left = y.left) (r : x.right = y.right) (e : x.edge = y.edge) :
    x = y := by
  cases x
  cases y
  simp_all

theorem empty_iff (x : Graph α) :
    x = empty ↔ noEdges x ∧ (∀ u, ¬ x.left u) ∧ (∀ u, ¬ x.right u) := by
  constructor
  · intro h
    subst x
    simp [noEdges, empty]
  · rintro ⟨e, l, r⟩
    apply same_graph
    · exact funext fun i => propext ⟨l i, False.elim⟩
    · exact funext fun i => propext ⟨r i, False.elim⟩
    · exact funext fun i => funext fun j => propext ⟨e i j, False.elim⟩

theorem seal_empty_iff (x : Graph α) : closePorts x = empty ↔ noEdges x := by
  rw [empty_iff, seal_data]
  simp [noEdges]

def raw (x a b : Graph α) := connect (discard x a) (discard x b)

def edgeConditions (x a b : Graph α) : Prop :=
  (∀ u v, x.edge u v → a.edge u v ∧ b.edge u v) ∧
  ((∀ u, x.right u → a.right u) ∨ (∀ v, x.left v → b.left v))

/-- The two remaining edge sets must be empty and the new rectangle
must have at least one empty side. -/
theorem raw_no_edges_iff (x a b : Graph α) :
    noEdges (raw x a b) ↔ edgeConditions x a b := by
  constructor
  · intro h
    constructor
    · intro u v e
      constructor
      · exact Classical.byContradiction fun ha => h u v (Or.inl ⟨e, ha⟩)
      · exact Classical.byContradiction fun hb => h u v (Or.inr (Or.inl ⟨e, hb⟩))
    · by_cases hr : ∀ u, x.right u → a.right u
      · exact .inl hr
      · right
        intro v hv
        apply Classical.byContradiction
        intro hb
        apply hr
        intro u hu
        exact Classical.byContradiction fun ha =>
          h u v (Or.inr (Or.inr ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩))
  · rintro ⟨e, side⟩ u v
    change ¬ ((x.edge u v ∧ ¬ a.edge u v) ∨ (x.edge u v ∧ ¬ b.edge u v) ∨
      ((x.right u ∧ ¬ a.right u) ∧ (x.left v ∧ ¬ b.left v)))
    rintro (ha | hb | cross)
    · exact ha.2 (e u v ha.1).1
    · exact hb.2 (e u v hb.1).2
    · rcases side with r | l
      · exact cross.1.2 (r u cross.1.1)
      · exact cross.2.2 (l v cross.2.1)

private theorem discard_empty_iff (p q : α → Prop) :
    (∀ u, ¬ (p u ∧ ¬ q u)) ↔ ∀ u, p u → q u := by
  constructor
  · exact fun h u hu => Classical.byContradiction fun hn => h u ⟨hu, hn⟩
  · exact fun h u hu => hu.2 (h u hu.1)

/-- Full graph equality also tests the two surviving outer ports. -/
theorem raw_empty_iff (x a b : Graph α) :
    raw x a b = empty ↔ edgeConditions x a b ∧
      (∀ u, x.left u → a.left u) ∧ (∀ v, x.right v → b.right v) := by
  rw [empty_iff, raw_no_edges_iff]
  simp only [raw, connect, discard, discard_empty_iff]

def delta (x a : Graph α) := merge (discard x a) (discard a x)

def test (x a b : Graph α) := closePorts (connect (delta x a) (delta x b))

private theorem cross_empty_iff (p q : α → Prop) :
    (∀ u v, ¬ (p u ∧ q v)) ↔ (∀ u, ¬ p u) ∨ (∀ v, ¬ q v) := by
  constructor
  · intro h
    by_cases hp : ∀ u, ¬ p u
    · exact .inl hp
    · exact .inr fun v hv => hp fun u hu => h u v ⟨hu, hv⟩
  · rintro (hp | hq) u v huv
    · exact hp u huv.1
    · exact hq v huv.2

private theorem delta_empty_iff (p q : α → Prop) :
    (∀ u, ¬ ((p u ∧ ¬ q u) ∨ (q u ∧ ¬ p u))) ↔ p = q := by
  constructor
  · intro h
    apply funext
    intro u
    apply propext
    constructor
    · exact fun hu => Classical.byContradiction fun hn => h u (Or.inl ⟨hu, hn⟩)
    · exact fun hu => Classical.byContradiction fun hn => h u (Or.inr ⟨hu, hn⟩)
  · rintro rfl u (h | h) <;> exact h.2 h.1

theorem flat_test_iff (x a b : α → Prop) :
    test (flat x) (flat a) (flat b) = empty ↔ x = a ∨ x = b := by
  unfold test
  rw [seal_empty_iff]
  simp only [noEdges, connect, delta, merge, discard, flat, false_and, false_or]
  rw [cross_empty_iff (fun u => (x u ∧ ¬ a u) ∨ (a u ∧ ¬ x u))
    (fun v => (x v ∧ ¬ b v) ∨ (b v ∧ ¬ x v))]
  rw [delta_empty_iff x a, delta_empty_iff x b]

/-- Observation external to the graph operations. The tags distinguish
a left port, a right port and a frozen edge, even for the same label. -/
inductive Mark (α : Type) where
  | left (u : α)
  | right (u : α)
  | edge (u v : α)

def observe (x : Graph α) : Mark α → Prop
  | .left u => x.left u
  | .right u => x.right u
  | .edge u v => x.edge u v

theorem observe_eq_iff (x y : Graph α) : observe x = observe y ↔ x = y := by
  constructor
  · intro h
    apply same_graph
    · exact funext fun u => congrFun h (.left u)
    · exact funext fun u => congrFun h (.right u)
    · exact funext fun u => funext fun v => congrFun h (.edge u v)
  · rintro rfl
    rfl

theorem tagged_test_iff (x a b : Graph α) :
    test (flat (observe x)) (flat (observe a)) (flat (observe b)) = empty ↔
      x = a ∨ x = b := by
  rw [flat_test_iff, observe_eq_iff, observe_eq_iff]

/-- Correcting a label that is wrong for both choices always helps. -/
theorem flip_toward_both (s t : Nat) :
    s * t < (s+1) * (t+1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- If the roots disagree on a label, a flip toward the first helps
exactly when its original distance s+1 is at most the second distance t. -/
theorem flip_toward_first (s t : Nat) :
    s * (t+1) < (s+1) * t ↔ s+1 ≤ t := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

end LatticeFiltration.DiscardRoots
