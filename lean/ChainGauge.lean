import Std

/-! CLXII. At an integral exponent bound, remember the scaled residue.
The first model uses fixed-size endomorphisms abstractly. The arithmetic
model checks the entrywise reduction rule for finite dot products. -/
namespace ChainGauge

structure Filtered (A B : Type) [Mul A] [Add A] [Mul B] [Add B] [OfNat B 0] where
  level : Int → A → Prop
  lead : Int → A → B
  prod : ∀ i j x y, level i x → level j y →
    level (i+j) (y*x) ∧ lead (i+j) (y*x) = lead j y * lead i x
  sum : ∀ i x y, level i x → level i y →
    level i (x+y) ∧ lead i (x+y) = lead i x + lead i y
  strict : ∀ i x, level i x → (level (i-1) x ↔ lead i x = 0)

variable {A B : Type} [Mul A] [Add A] [Mul B] [Add B] [OfNat B 0]

/-- A list of maps in application order, with powers and residues. -/
structure Term (A B : Type) where
  bound : Int
  op : A
  residue : B

def valid (F : Filtered A B) (x : Term A B) : Prop :=
  F.level x.bound x.op ∧ F.lead x.bound x.op = x.residue

def step (x y : Term A B) : Term A B :=
  ⟨x.bound + y.bound, y.op*x.op, y.residue*x.residue⟩

theorem path (F : Filtered A B) (x : Term A B) (xs : List (Term A B))
    (hx : valid F x) (hs : ∀ y ∈ xs, valid F y) :
    valid F (xs.foldl step x) := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    · obtain ⟨hy, ey⟩ := hs y (by simp)
      obtain ⟨hz, ez⟩ := F.prod _ _ _ _ hx.1 hy
      exact ⟨hz, ez.trans (by rw [ey, hx.2]; rfl)⟩
    · exact fun z h => hs z (by simp [h])

/-- Once both terms are at a common bound, cancellation saves a full
level exactly when the two leading residues sum to zero. -/
theorem sum_drop (F : Filtered A B) (i : Int) (x y : A)
    (hx : F.level i x) (hy : F.level i y) :
    F.level (i-1) (x+y) ↔ F.lead i x + F.lead i y = 0 := by
  obtain ⟨h, e⟩ := F.sum i x y hx hy
  rw [F.strict i (x+y) h, e]

/-- Each row-column pair records residue representatives and carries. -/
structure Entry where
  a : Int
  b : Int
  x : Int
  y : Int

def dot (p : Int) (row : List Entry) : Int :=
  (row.map fun r => (r.a + p*r.x)*(r.b + p*r.y)).sum

def reduced (row : List Entry) : Int :=
  (row.map fun r => r.a*r.b).sum

theorem dot_carry (p : Int) (row : List Entry) :
    ∃ c : Int, dot p row = reduced row + p*c := by
  induction row with
  | nil => exact ⟨0, by simp [dot, reduced]⟩
  | cons r rs ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + r.a*r.y + r.x*r.b + p*r.x*r.y, ?_⟩
    simp only [dot, reduced, List.map_cons, List.sum_cons] at hc ⊢
    rw [hc]
    grind

theorem dot_drop (p : Int) (row : List Entry) :
    p ∣ dot p row ↔ p ∣ reduced row := by
  obtain ⟨c, eq⟩ := dot_carry p row
  rw [eq]
  constructor
  · intro h
    simpa using Int.dvd_sub h (show p ∣ p*c from ⟨c, rfl⟩)
  · exact fun h => Int.dvd_add h ⟨c, rfl⟩

end ChainGauge
