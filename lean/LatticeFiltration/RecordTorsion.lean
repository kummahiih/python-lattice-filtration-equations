import Std

/-! Integer targets and sums of functions of proper subrecords. -/
namespace LatticeFiltration.RecordTorsion

/-- On two slices one only needs to fit their difference on the overlap. -/
theorem binary_iff {B C : Type} (S : Bool → B → C → Prop) (q : Bool → B → C → Int) :
    (∃ (u : Bool → B → Int) (v : Bool → C → Int) (w : B → C → Int),
      ∀ a b c, S a b c → q a b c = u a b + v a c + w b c) ↔
    (∃ (s : B → Int) (t : C → Int), ∀ b c, S false b c → S true b c →
      q true b c - q false b c = s b + t c) := by
  constructor
  · rintro ⟨u, v, w, h⟩
    refine ⟨fun b => u true b - u false b, fun c => v true c - v false c, ?_⟩
    intro b c h₀ h₁
    rw [h _ _ _ h₁, h _ _ _ h₀]
    dsimp
    omega
  · classical
    rintro ⟨s, t, h⟩
    refine ⟨fun a b => if a then s b else 0, fun a c => if a then t c else 0,
      fun b c => if S false b c then q false b c else q true b c - s b - t c, ?_⟩
    intro a b c ha
    cases a with
    | false => simp [ha]
    | true =>
      by_cases h₀ : S false b c
      · have d := h b c h₀ ha
        simp [h₀]
        omega
      · simp [h₀]
        omega

section Signed

variable {α : Type} [DecidableEq α]

def unitAt (i j : α) : Int := if j = i then 1 else 0

def weight (s : α → Int) (xs : List α) (q : α → Int) : Int :=
  (xs.map fun i => s i * q i).sum

/-- A lattice of functions is closed under integral linear combinations. -/
structure Closed (P : (α → Int) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {u v}, P u → P v → P (fun i => u i + v i)
  scale : ∀ (c : Int) {u}, P u → P (fun i => c * u i)

/-- Cross one edge by negating the known sign and subtracting the
previous relation from the two-point fiber indicator. -/
theorem along_edge (P : (α → Int) → Prop) (hP : Closed P) (a i k : α) (t : Int)
    (step : P (fun j => unitAt i j + unitAt k j))
    (known : P (fun j => unitAt i j - t * unitAt a j)) :
    P (fun j => unitAt k j - (-t) * unitAt a j) := by
  have aux := hP.add step (hP.scale (-1) known)
  suffices (fun j => unitAt i j + unitAt k j + (-1) * (unitAt i j - t * unitAt a j)) =
      (fun j => unitAt k j - (-t) * unitAt a j) from this ▸ aux
  funext j
  simp [Int.neg_mul]
  omega

/-- The hypothesis on basis units can be supplied by paths of two-point
fibers. Reduce every coordinate to a multiple of the same unit. -/
theorem reduce_to_unit (P : (α → Int) → Prop) (hP : Closed P)
    (s : α → Int) (a : α)
    (paths : ∀ i, P (fun j => unitAt i j - s i * unitAt a j))
    (xs : List α) (nd : xs.Nodup) (q : α → Int) :
    P (fun j => (if j ∈ xs then q j else 0) - weight s xs q * unitAt a j) := by
  induction xs with
  | nil => simpa [weight] using hP.zero
  | cons i xs ih =>
    obtain ⟨h, hd⟩ := List.nodup_cons.mp nd
    have step := hP.add (hP.scale (q i) (paths i)) (ih hd)
    suffices (fun j => q i * (unitAt i j - s i * unitAt a j) +
        ((if j ∈ xs then q j else 0) - weight s xs q * unitAt a j)) =
        (fun j => (if j ∈ i :: xs then q j else 0) - weight s (i :: xs) q * unitAt a j)
        from this ▸ step
    funext j
    by_cases hj : j = i
    · subst j
      simp [weight, unitAt, h]
      grind
    · simp [weight, unitAt, hj]
      grind

/-- A witness of weight m and the path relations make the divisibility
obstruction complete. The test applies to any integer weights. -/
theorem signed_iff (P : (α → Int) → Prop) (hP : Closed P)
    (s : α → Int) (a : α)
    (paths : ∀ i, P (fun j => unitAt i j - s i * unitAt a j))
    (xs : List α) (nd : xs.Nodup) (full : ∀ j, j ∈ xs)
    (m : Int) (necessary : ∀ q, P q → m ∣ weight s xs q)
    (w : α → Int) (hw : P w) (value : weight s xs w = m) (q : α → Int) :
    P q ↔ m ∣ weight s xs q := by
  refine ⟨necessary q, ?_⟩
  rintro ⟨k, hk⟩
  have normal (f : α → Int) : P (fun j => f j - weight s xs f * unitAt a j) := by
    simpa [full] using reduce_to_unit P hP s a paths xs nd f
  have nw := normal w
  rw [value] at nw
  have multiple : P (fun j => m * unitAt a j) := by
    simpa [Int.neg_sub, ← Int.add_sub_assoc, Int.add_comm (w _)] using hP.add hw (hP.scale (-1) nw)
  have nq := normal q
  rw [hk] at nq
  have aux := hP.add nq (hP.scale k multiple)
  simpa [← Int.mul_assoc, Int.mul_comm k m] using aux

end Signed
end LatticeFiltration.RecordTorsion
