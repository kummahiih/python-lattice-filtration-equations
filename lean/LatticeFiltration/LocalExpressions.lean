import Std.Tactic

/-!
One flat selection supplies the same bits at both ports and no edges.
Constants may have unrelated ports and arbitrary frozen edges.
No identity port passes through a product in this model.
-/
namespace LatticeFiltration.LocalExpressions

inductive Expr (V : Type) where
  | pick
  | graph (l r : V → Bool) (edges : V → V → Bool)
  | join (p q : Expr V)
  | discard (p q : Expr V)
  | link (p q : Expr V)

variable {V : Type}

def left (x : V → Bool) (u : V) : Expr V → Bool
  | .pick => x u
  | .graph l _ _ => l u
  | .join p q => left x u p || left x u q
  | .discard p q => left x u p && !(left x u q)
  | .link p _ => left x u p

def right (x : V → Bool) (u : V) : Expr V → Bool
  | .pick => x u
  | .graph _ r _ => r u
  | .join p q => right x u p || right x u q
  | .discard p q => right x u p && !(right x u q)
  | .link _ q => right x u q

def edge (x : V → Bool) (u v : V) : Expr V → Bool
  | .pick => false
  | .graph _ _ edges => edges u v
  | .join p q => edge x u v p || edge x u v q
  | .discard p q => edge x u v p && !(edge x u v q)
  | .link p q => edge x u v p || edge x u v q || (right x u p && left x v q)

theorem left_local (e : Expr V) (x y : V → Bool) (u : V) (hu : x u = y u) :
    left x u e = left y u e := by
  induction e with
  | pick => exact hu
  | graph => rfl
  | join p q hp hq => simp only [left, hp, hq]
  | discard p q hp hq => simp only [left, hp, hq]
  | link p q hp _ => exact hp

theorem right_local (e : Expr V) (x y : V → Bool) (u : V) (hu : x u = y u) :
    right x u e = right y u e := by
  induction e with
  | pick => exact hu
  | graph => rfl
  | join p q hp hq => simp only [right, hp, hq]
  | discard p q hp hq => simp only [right, hp, hq]
  | link p q _ hq => exact hq

/-- Only the two input bits at the endpoints can affect an output edge. -/
theorem edge_local (e : Expr V) (x y : V → Bool) (u v : V)
    (hu : x u = y u) (hv : x v = y v) :
    edge x u v e = edge y u v e := by
  induction e with
  | pick => rfl
  | graph => rfl
  | join p q hp hq => simp only [edge, hp, hq]
  | discard p q hp hq => simp only [edge, hp, hq]
  | link p q hp hq =>
    simp only [edge, hp, hq, right_local p x y u hu, left_local q x y v hv]

def vote (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def majority (x y z : V → Bool) (u : V) : Bool := vote (x u) (y u) (z u)

/-- One of the three inputs agrees with both endpoint votes. -/
private theorem two_votes (a b c d e f : Bool) :
    (vote a b c = a ∧ vote d e f = d) ∨
    (vote a b c = b ∧ vote d e f = e) ∨
    (vote a b c = c ∧ vote d e f = f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def EdgeRoot (e : Expr V) (x : V → Bool) : Prop :=
  ∀ u v, edge x u v e = false

theorem majority_edge_root (e : Expr V) (x y z : V → Bool)
    (hx : EdgeRoot e x) (hy : EdgeRoot e y) (hz : EdgeRoot e z) :
    EdgeRoot e (majority x y z) := by
  intro u v
  rcases two_votes (x u) (y u) (z u) (x v) (y v) (z v) with
    ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact (edge_local e (majority x y z) x u v hu hv).trans (hx u v)
  · exact (edge_local e (majority x y z) y u v hu hv).trans (hy u v)
  · exact (edge_local e (majority x y z) z u v hu hv).trans (hz u v)

def FullRoot (e : Expr V) (x : V → Bool) : Prop :=
  EdgeRoot e x ∧ ∀ u, left x u e = false ∧ right x u e = false

theorem majority_full_root (e : Expr V) (x y z : V → Bool)
    (hx : FullRoot e x) (hy : FullRoot e y) (hz : FullRoot e z) :
    FullRoot e (majority x y z) := by
  refine ⟨majority_edge_root e x y z hx.1 hy.1 hz.1, ?_⟩
  intro u
  have ports (w : V → Bool) (hw : FullRoot e w) (h : majority x y z u = w u) :
      left (majority x y z) u e = false ∧ right (majority x y z) u e = false :=
    ⟨(left_local e (majority x y z) w u h).trans (hw.2 u).1,
     (right_local e (majority x y z) w u h).trans (hw.2 u).2⟩
  rcases two_votes (x u) (y u) (z u) (x u) (y u) (z u) with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ports x hx h
  · exact ports y hy h
  · exact ports z hz h

end LatticeFiltration.LocalExpressions
