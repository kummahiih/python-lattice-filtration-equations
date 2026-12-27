import LatticeFiltration.OrbitOverlap

/-! Exact observations on a common domain. An index type can be the subtype
of selected tests. Different tests may have different result types. -/

namespace LatticeFiltration.Observations

variable {α β γ δ ι : Type}

/-- An ordered version of a surviving pair label. Swapping the two states
does not affect the predicate. -/
def Unresolved (read : α → β) (target : α → γ) (x y : α) : Prop :=
  read x = read y ∧ target x ≠ target y

theorem unresolved_pair (read : α → β) (extra : α → δ) (target : α → γ) (x y : α) :
    Unresolved (fun z => (read z, extra z)) target x y ↔
      Unresolved read target x y ∧ extra x = extra y := by
  simp only [Unresolved, Prod.mk.injEq, and_assoc, and_left_comm, and_comm]

/-- A family finishes the job iff it separates each surviving pair.
The empty family tests whether the first reading alone suffices. -/
theorem determines_iff_cover {B : ι → Type} (read : α → β) (extra : ∀ i, α → B i)
    (target : α → γ) :
    Determines (fun x => (read x, fun i => extra i x)) target ↔
      ∀ x y, Unresolved read target x y → ∃ i, extra i x ≠ extra i y := by
  constructor
  · rintro h x y ⟨eq, ne⟩
    apply Classical.byContradiction
    intro miss
    apply ne
    apply h x y
    refine Prod.ext eq (funext fun i => ?_)
    exact Classical.byContradiction fun hi => miss ⟨i, hi⟩
  · intro h x y eq
    obtain ⟨same, rest⟩ := Prod.mk.inj eq
    exact Classical.byContradiction fun ne => by
      obtain ⟨i, hi⟩ := h x y ⟨same, ne⟩
      exact hi (congrFun rest i)

/-- The next reading can depend on the first answer. Its obligation
is restricted to the fiber on which it is used. -/
theorem determines_iff_fibers (read : α → β) (next : β → α → δ) (target : α → γ) :
    Determines (fun x => (read x, next (read x) x)) target ↔
      ∀ b, Determines (fun x : {x // read x = b} => next b x.val)
        (fun x => target x.val) := by
  constructor
  · intro h b x y eq
    apply h x.val y.val
    simp only [x.property, y.property, Prod.mk.injEq, true_and]
    exact eq
  · intro h x y eq
    obtain ⟨same, rest⟩ := Prod.mk.inj eq
    rw [← same] at rest
    exact h (read x) ⟨x, rfl⟩ ⟨y, same.symm⟩ rest

section Lattice

/-- Only translation invariance of the equality relation is needed.
In particular, the value labels need no group structure. -/
def TranslationStable (f : (ι → Int) → β) : Prop :=
  ∀ x y z : ι → Int, f x = f y → f (fun i => x i + z i) = f (fun i => y i + z i)

theorem stable_of_additive (f : (ι → Int) → β) (op : β → β → β)
    (add : ∀ x y, f (fun i => x i + y i) = op (f x) (f y)) :
    TranslationStable f := by
  intro x y z eq
  rw [add, add, eq]

/-- Transport a pair to a fiber through any specified point. -/
theorem TranslationStable.translate {f : (ι → Int) → β} (hf : TranslationStable f)
    (a x y : ι → Int) :
    f x = f y ↔ f a = f (fun i => y i + (a i - x i)) := by
  constructor
  · intro eq
    have h := hf x y (fun i => a i - x i) eq
    rwa [show (fun i => x i + (a i - x i)) = a by funext i; omega] at h
  · intro eq
    have h := hf _ _ (fun i => x i - a i) eq
    rwa [show (fun i => a i + (x i - a i)) = x by funext i; omega,
      show (fun i => y i + (a i - x i) + (x i - a i)) = y by funext i; omega] at h

/-- A single complete fiber where the target is constant certifies a
fixed family on the entire lattice. The family can come from one leaf of
a successful adaptive tree, provided the leaf retains the whole fiber. -/
theorem determines_iff_at {κ : Type} {B : κ → Type} {read : ∀ k, (ι → Int) → B k}
    {target : (ι → Int) → γ} (hr : ∀ k, TranslationStable (read k))
    (ht : TranslationStable target) (a : ι → Int) :
    Determines (fun x k => read k x) target ↔
      ∀ y, (∀ k, read k a = read k y) → target a = target y := by
  constructor
  · exact fun h y eq => h a y (funext eq)
  · intro h x y eq
    apply (ht.translate a x y).mpr
    exact h _ fun k => ((hr k).translate a x y).mp (congrFun eq k)

/-- For additive maps, equality to the value at zero is kernel membership. -/
theorem determines_iff_kernel {κ : Type} {B : κ → Type} {read : ∀ k, (ι → Int) → B k}
    {target : (ι → Int) → γ} (hr : ∀ k, TranslationStable (read k))
    (ht : TranslationStable target) :
    Determines (fun x k => read k x) target ↔
      ∀ d, (∀ k, read k (fun _ => 0) = read k d) → target (fun _ => 0) = target d :=
  determines_iff_at hr ht (fun _ => 0)

end Lattice

/-- A spread estimate for a preimage of dimension u transfers to the
restricted gain r-m. Here d is the missing dimension in a target of
dimension D, n-r the discarded dimension, and E/F the spread allowance.
This is the arithmetic step with denominators cleared. -/
theorem restricted_gain (n r u m D d E F : Nat)
    (hr : r ≤ n) (hu : m ≤ u) (hm : m ≤ r)
    (spread : 2*D*F*u + d*F*n ≤ (2*F+E)*D*n) :
    F*n*d ≤ 2*D*F*(r-m) + D*(E*n+2*F*(n-r)) := by
  have bound := Nat.mul_le_mul_left (2*D*F) hu
  have count : (2*F+E)*D*n =
      2*D*F*m + (2*D*F*(r-m) + D*(E*n+2*F*(n-r))) := by
    have eq : n = m + (r-m) + (n-r) := by omega
    calc
      _ = 2*D*F*n + D*(E*n) := by grind
      _ = 2*D*F*(m + (r-m) + (n-r)) + D*(E*n) := by rw [← eq]
      _ = _ := by grind
  rw [count, Nat.mul_assoc d, Nat.mul_comm d] at spread
  omega

/-- Integer dot product before division by the square of q-1.
Each predicate is a row of the incidence matrix. -/
def incidenceDot (q : Int) (xs : List α) (a b : α → Bool) : Int :=
  (xs.map fun x => (if a x then q-1 else -1) * (if b x then q-1 else -1)).sum

/-- Count common neighbors, with repeated entries counted separately. -/
theorem incidence_dot (q : Int) (xs : List α) (a b : α → Bool) :
    incidenceDot q xs a b = q*q*(xs.countP fun x => a x && b x)
      - q*((xs.countP a : Int) + xs.countP b) + xs.length := by
  induction xs with
  | nil => simp [incidenceDot]
  | cons x xs ih =>
    unfold incidenceDot at ih ⊢
    rw [List.map_cons, List.sum_cons, ih]
    cases ha : a x <;> cases hb : b x <;>
      simp only [List.countP_cons, ha, hb, Bool.and_self, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, List.length_cons, Int.natCast_add,
        Int.natCast_succ, Int.natCast_zero] <;> grind

/-- Orthogonality from the three supplied incidence counts. -/
theorem incidence_orthogonal (q : Int) (xs : List α) (a b : α → Bool)
    (ha : q*xs.countP a = xs.length) (hb : q*xs.countP b = xs.length)
    (hab : q*q*(xs.countP fun x => a x && b x) = xs.length) :
    incidenceDot q xs a b = 0 := by
  rw [incidence_dot, Int.mul_add, ha, hb, hab]
  omega

end LatticeFiltration.Observations
