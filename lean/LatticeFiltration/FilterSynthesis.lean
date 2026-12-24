import Std

/-!
DSP II. Two ingredients in the inverse problem for finite records.
One detector is reused at every tick. Generation modulo a nilpotent
shift suffices for generation. The duality and Smith computation in
the chapter are separate mathematical arguments.
-/
namespace LatticeFiltration.FilterSynthesis

/-- Prefix-complete testing uses an end-of-record functional on every
shifted input. This also applies to a tuple of simultaneous tests. -/
def Accepts {X : Type} (D : X → X) (test : X → Prop) (n : Nat) (x : X) :=
  ∀ i, i < n → test (Nat.repeat D i x)

theorem realize {X : Type} (D : X → X) (test : X → Prop) (n : Nat)
    (x : X) (h : ∀ v, test v → test (D v)) :
    Accepts D test (n+1) x ↔ test x := by
  constructor
  · intro hx
    exact hx 0 (Nat.zero_lt_succ n)
  · intro hx i hi
    clear hi
    induction i with
    | zero => exact hx
    | succ i ih => exact h _ ih

theorem necessary {X : Type} (D : X → X) (test : X → Prop) (n : Nat)
    (nil : ∀ x, test (Nat.repeat D n x)) (x : X) (h : Accepts D test n x) :
    Accepts D test n (D x) := by
  intro i hi
  have move (k : Nat) : Nat.repeat D k (D x) = Nat.repeat D (k+1) x := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg D ih
  rw [move]
  by_cases he : i+1 = n
  · rw [he]; exact nil x
  · exact h _ (by omega)

/-- W is the character group, G the shift-closed subgroup generated
by the proposed channels. The hypothesis lift expresses W = G + D W.
Only invariance, distributivity and closure under sums are needed. -/
theorem lift_generators {W : Type} [Add W] (D : W → W) (G : W → Prop)
    (add : ∀ u v, D (u + v) = D u + D v)
    (plus : ∀ u v, G u → G v → G (u + v))
    (closed : ∀ u, G u → G (D u))
    (lift : ∀ w, ∃ u v, G u ∧ w = u + D v)
    (n : Nat) (nil : ∀ w, G (Nat.repeat D n w)) : ∀ w, G w := by
  have step (i : Nat) (hi : ∀ w, G (Nat.repeat D (i+1) w)) :
      ∀ w, G (Nat.repeat D i w) := by
    intro w
    obtain ⟨u,v,hu,rfl⟩ := lift w
    have hu' (k : Nat) : G (Nat.repeat D k u) := by
      induction k with
      | zero => exact hu
      | succ k ih => exact closed _ ih
    have split (k : Nat) :
        Nat.repeat D k (u + D v) = Nat.repeat D k u + Nat.repeat D (k+1) v := by
      induction k with
      | zero => rfl
      | succ k ih => exact (congrArg D ih).trans (add _ _)
    rw [split]
    exact plus _ _ (hu' i) (hi v)
  induction n with
  | zero => exact nil
  | succ n ih => exact ih (step n nil)

end LatticeFiltration.FilterSynthesis
