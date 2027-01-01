import Std

/-!
CCXXX. Logical part of the flag comparison. For a fixed column and
already exposed columns, eligible sections prescribe prefixes. Only
pairwise consistency on common prefixes is required. In this model
a prescription is represented by its length and its entries, and all
witnesses are supplied. No finite-field or metric hypotheses are proved.
-/
namespace LatticeFiltration.ExtremalPersistence

variable {W A : Type}

/-- Column entries prescribed up to a local drop count. -/
def Agrees (x y : Nat → A) (h : Nat) : Prop :=
  ∀ i, i < h → x i = y i

/-- A longest eligible prescription works for every shorter prefix,
even if the underlying sections have no common lift. -/
theorem longest (length : W → Nat) (target : W → Nat → A)
    (compatible : ∀ u v, Agrees (target u) (target v) (min (length u) (length v)))
    (best : W) (maximal : ∀ w, length w ≤ length best)
    (column : Nat → A) (w : W) (h : Nat) (bound : h ≤ length w)
    (hit : Agrees column (target w) h) :
    Agrees column (target best) h := by
  intro i hi
  exact (hit i hi).trans (compatible w best i (by have := maximal w; omega))

/-- The two histories must be compared on the same input. -/
def Covers (bad coord : Nat → Prop) : Prop :=
  ∀ h, bad h → coord h

/-- The endpoint recurrence has a single forbidden rectangle per cut.
Both histories use their respective local counts at the same prefix. -/
theorem rectangle {left right : Nat → Prop} {a b : Nat}
    (l : Covers left (fun h => a ≤ h)) (r : Covers right (fun h => h ≤ b))
    (x y : Nat → Nat) (last : Nat)
    (safe : ∀ t, t ≤ last → x t < a ∨ b < y t) :
    ∀ t, t ≤ last → ¬ (left (x t) ∧ right (y t)) := by
  intro t ht bad
  have ha : a ≤ x t := l _ bad.1
  have hb : y t ≤ b := r _ bad.2
  have := safe t ht
  omega

/-- Reindexing outcomes with the same weights and deleting extra
successes can only decrease the passing mass. -/
def mass (pass : W → Bool) (weight : W → Nat) : List W → Nat
  | [] => 0
  | w :: ws => (if pass w then weight w else 0) + mass pass weight ws

theorem comparison (cube actual : W → Bool) (weight : W → Nat)
    (change : W → W) (same : ∀ w, weight (change w) = weight w)
    (cover : ∀ w, cube (change w) = true → actual w = true)
    (ws : List W) :
    mass cube weight (ws.map change) ≤ mass actual weight ws := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    simp only [List.map_cons, mass, same]
    apply Nat.add_le_add _ ih
    by_cases h : cube (change w) = true
    · simp [h, cover w h]
    · simp [h]

end LatticeFiltration.ExtremalPersistence
