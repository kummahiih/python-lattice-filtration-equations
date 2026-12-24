import Std.Tactic
import Init.Data.Rat.Lemmas

/-! DSP IV. The guard calculus and separating-cut certificates in a common
state chart. Predicates may be lattice membership tests, but no arithmetic
closure, finite index, or Python implementation is inferred here. -/
namespace LatticeFiltration.ArithmeticRewrites

variable {X V : Type}

/-- The domain of a rational transport followed by another guarded transport,
expressed in the source coordinates. -/
def pull (f : X → X) (D H : X → Prop) : X → Prop :=
  fun x => D x ∧ H (f x)

theorem pull_assoc (f g : X → X) (D H K : X → Prop) (x : X) :
    pull (g ∘ f) (pull f D H) K x ↔ pull f D (pull g H K) x := by
  change (D x ∧ H (f x)) ∧ K (g (f x)) ↔ D x ∧ H (f x) ∧ K (g (f x))
  exact and_assoc

theorem pull_id_left (D : X → Prop) (x : X) :
    pull id (fun _ => True) D x ↔ D x := by simp [pull]

theorem pull_id_right (f : X → X) (D : X → Prop) (x : X) :
    pull f D (fun _ => True) x ↔ D x := by simp [pull]

theorem reverse_domain (f g : X → X) (D : X → Prop)
    (left : ∀ x, g (f x) = x) (x : X) :
    pull f D (fun y => D (g y)) x ↔ D x := by
  simp [pull, left]

theorem inverse_graph (f g : X → X) (D : X → Prop)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) (x y : X) :
    (D x ∧ f x = y) ↔ (D (g y) ∧ g y = x) := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨by rw [left]; exact hx, left x⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨hy, right y⟩

/-- A path's common-chart domain is the conjunction of all visited tests. -/
def Domain (A : V → X → Prop) (p : List V) (x : X) : Prop :=
  ∀ v ∈ p, A v x

theorem domain_append (A : V → X → Prop) (p q : List V) (x : X) :
    Domain A (p ++ q) x ↔ Domain A p x ∧ Domain A q x := by
  simp only [Domain, List.mem_append]
  constructor
  · intro h
    exact ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩
  · intro h v hv
    exact hv.elim (h.1 v) (h.2 v)

/-- Deleting constraints can only enlarge the eligible source domain.
The caller must separately ensure the shortened list is still a path. -/
theorem domain_mono (A : V → X → Prop) {p q : List V}
    (h : ∀ v ∈ q, v ∈ p) (x : X) (hx : Domain A p x) : Domain A q x :=
  fun v hv => hx v (h v hv)

theorem dominance (D E H : X → Prop) (h : ∀ x, D x → E x)
    (f : X → X) (x : X) (hx : pull f D H x) : pull f E H x :=
  ⟨h x hx.1, hx.2⟩

/-- The suffix-product row changes by the forced adjacent section map.
Here u = r + b*s, v = r and the scale t satisfies t*b = a.
The claim is coefficientwise, so no polynomial library is required. -/
theorem suffix_swap (r s a b t : Rat) (h : t*b = a) :
    r + t * ((r+b*s)-r) = r+a*s := by
  grind

/-- A ring-valued guard is stable under an integral swap coefficient.
For prime-local integrality the acceptance predicate is membership in
the localization of the integers at the prime; its closure is a premise. -/
theorem local_swap (R : Rat → Prop)
    (add : ∀ x y, R x → R y → R (x+y))
    (sub : ∀ x y, R x → R y → R (x-y))
    (mul : ∀ x y, R x → R y → R (x*y))
    (t u v : Rat) (ht : R t) (hu : R u) (hv : R v) :
    R (v+t*(u-v)) :=
  add _ _ hv (mul _ _ ht (sub _ _ hu hv))

/-- An induced-graph path, admitting the same prescribed grid at every vertex. -/
inductive Route (adj : V → V → Prop) (good : V → Prop) : V → V → Prop
  | here (v : V) : good v → Route adj good v v
  | step {u v w : V} : good u → adj u v → Route adj good v w → Route adj good u w

theorem Route.start {adj : V → V → Prop} {good : V → Prop}
    {u v : V} (r : Route adj good u v) : good u := by
  cases r with
  | here _ h => exact h
  | step h _ _ => exact h

theorem cut {adj : V → V → Prop} {good inside : V → Prop}
    (closed : ∀ u v, inside u → adj u v → good v → inside v)
    {u v : V} (r : Route adj good u v) (hu : inside u) : inside v := by
  induction r with
  | here _ _ => exact hu
  | step hgood he hr ih =>
    exact ih (closed _ _ hu he hr.start)

/-- A cut's boundary rejection can be checked without trusting a search. -/
theorem obstruction {adj : V → V → Prop} {good inside : V → Prop}
    (reject : ∀ u v, inside u → adj u v → ¬ inside v → ¬ good v)
    {u v : V} (hu : inside u) (hv : ¬ inside v) : ¬ Route adj good u v := by
  classical
  intro r
  apply hv
  apply cut (good := good) (inside := inside) _ r hu
  intro a b ha hab hb
  by_cases hn : inside b
  · exact hn
  · exact False.elim (reject a b ha hab hn hb)

end LatticeFiltration.ArithmeticRewrites
