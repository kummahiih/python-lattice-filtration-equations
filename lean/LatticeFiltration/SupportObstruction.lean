import Std

/-!
Sharp obstruction for the original Weyl errors on the two optional masks.
Coordinates are lifted to the integers. Mesh is the consequence of positive
quadrature at L < 2w. The separate short Fourier-window argument gives
the separation and the missing V lag of 10.
-/
namespace SupportObstruction

def Mesh (P : Int → Prop) : Prop := ∀ t, ∃ y, P y ∧ t < y ∧ y < t+60

structure Layout (U V : Int → Prop) : Prop where
  three : ∀ x, U x → x % 6 = 3
  five : ∀ x, V x → x % 30 = 5 ∨ x % 30 = 25
  sep : ∀ u v, U u → V v → u-v < -14 ∨ 14 < u-v
  ten : ∀ x, V x → ¬ V (x+10)

variable {U V : Int → Prop}

/-- Only lag zero can be shared by both diagonal supports in the range of the paper. -/
theorem common_lag (x y h : Int) (lo : -28 ≤ h) (hi : h ≤ 28)
    (ux : x % 6 = 3) (ux' : (x+h) % 6 = 3)
    (vy : y % 30 = 5 ∨ y % 30 = 25)
    (vy' : (y+h) % 30 = 5 ∨ (y+h) % 30 = 25) : h = 0 := by omega

/-- Crucially, a possible length-20 gap begins at residue 5.
The nearest U sites on its two outside flanks would be 60 apart. -/
theorem small_gap (r : Layout U V) (mu : Mesh U)
    {x y : Int} (a : V x) (b : V y) (lt : x < y) (short : y < x+60) :
    (x % 30 = 5 ∧ y % 30 = 25 ∧ y = x+50) ∨
    (x % 30 = 25 ∧ y % 30 = 5 ∧ y = x+40) := by
  have ax := r.five x a
  have by' := r.five y b
  have h10 : y ≠ x+10 := fun he => r.ten x a (he ▸ b)
  have h20 : y ≠ x+20 := by
    intro he
    obtain ⟨u, hu, lo, hi⟩ := mu (x-20)
    have src := r.three u hu
    have left := r.sep u x hu a
    have right := r.sep u y hu b
    omega
  have h30 : y ≠ x+30 := by
    intro he
    obtain ⟨u, hu, lo, hi⟩ := mu (x-15)
    have src := r.three u hu
    have left := r.sep u x hu a
    have right := r.sep u y hu b
    omega
  omega

theorem successor (r : Layout U V) (mu : Mesh U) (mv : Mesh V)
    {x : Int} (a : V x) :
    (x % 30 = 5 → V (x+50)) ∧ (x % 30 = 25 → V (x+40)) := by
  obtain ⟨y, b, lo, hi⟩ := mv x
  have g := small_gap r mu a b lo hi
  constructor
  · intro h
    rwa [← show y = x+50 by omega]
  · intro h
    rwa [← show y = x+40 by omega]

/-- Classify the whole right half-line of sites, with no bound on L. -/
theorem two_residues (r : Layout U V) (mu : Mesh U) (mv : Mesh V)
    {x y : Int} (a : V x) (b : V y) (base : x % 30 = 5) (le : x ≤ y) :
    (y-x) % 90 = 0 ∨ (y-x) % 90 = 50 := by
  have step : ∀ n : Nat, ∀ t : Int, V t → t % 30 = 5 → t ≤ y → y-t ≤ n →
      (y-t) % 90 = 0 ∨ (y-t) % 90 = 50 := by
    intro n
    induction n with
    | zero => intro t ht hb hl hs; omega
    | succ n ih =>
      intro t ht hb hl hs
      have m := (successor r mu mv ht).1 hb
      by_cases h : y < t+60
      · by_cases eq : t = y
        · omega
        have g := small_gap r mu ht b (by omega) h
        omega
      by_cases h' : y < t+90
      · have g := small_gap r mu m b (by omega) (by omega)
        omega
      have p := (successor r mu mv m).2 (by omega)
      have next := ih (t+50+40) p (by omega) (by omega) (by omega)
      omega
  exact step (y-x).toNat x a base le (by omega)

/-- The original Fourier frequency L/3 is an integer in the tested window. -/
theorem periodic_pattern (r : Layout U V) (mu : Mesh U) (mv : Mesh V)
    (L B : Int) (pos : 0 < L) (short : L < 2*(2*B+1))
    (period : ∀ x, V x → V (x+30*L)) :
    ∃ k x : Int, 1 ≤ k ∧ k ≤ 2*B ∧ 30*L = 90*k ∧
      ∀ y, 0 ≤ y → V y → (y-x) % 90 = 0 ∨ (y-x) % 90 = 50 := by
  obtain ⟨x, a, hb, hx⟩ : ∃ t, V t ∧ t % 30 = 5 ∧ t ≤ 0 := by
    obtain ⟨t, h, _, b⟩ := mv (-100)
    rcases r.five _ h with e|e
    · exact ⟨t, h, e, by omega⟩
    · exact ⟨t+40, (successor r mu mv h).2 e, by omega, by omega⟩
  have gap := two_residues r mu mv a (period _ a) hb (by omega)
  refine ⟨L/3, x, by omega, by omega, by omega, ?_⟩
  intro y hy vy
  exact two_residues r mu mv a vy hb (by omega)

open Lean.Grind
variable {F : Type} [Field F]

/-- The two phases a and b obey z + ab/z = a+b. Average over arbitrary
masses. No ordering is needed because both frequency signs are tested. -/
def avg (p f : Int → F) : List Int → F
  | [] => 0
  | y :: ys => p y * f y + avg p f ys

theorem two_phase (ys : List Int) (p z t : Int → F) (a b : F)
    (inv : ∀ y ∈ ys, z y * t y = 1)
    (vals : ∀ y ∈ ys, z y = a ∨ z y = b) :
    avg p z ys + a*b*avg p t ys = (a+b)*avg p (fun _ => 1) ys := by
  induction ys with
  | nil => simp [avg]; grind
  | cons y ys ih =>
    have step := ih (fun i hi => inv i (by simp [hi])) (fun i hi => vals i (by simp [hi]))
    have hy := inv y (by simp)
    have hz : z y + a*b*t y = a+b := by
      rcases vals y (by simp) with e|e <;> grind
    simp only [avg]
    grind

/-- z(y) is the exponential of y/90 turns. Its inverse t(y) gives
the negative frequency. Non-antipodality only needs that the period is
90 and the two residues differ by 50. -/
theorem forced_moment (r : Layout U V) (mu : Mesh U) (mv : Mesh V)
    (L B : Int) (pos : 0 < L) (short : L < 2*(2*B+1))
    (period : ∀ x, V x → V (x+30*L))
    (ys : List Int) (sites : ∀ y ∈ ys, 0 ≤ y ∧ V y)
    (p z t : Int → F) (norm : avg p (fun _ => 1) ys = 1)
    (inv : ∀ y ∈ ys, z y * t y = 1)
    (cyc : ∀ u v, (u-v) % 90 = 0 → z u = z v)
    (apart : ∀ u, z u + z (u+50) ≠ 0) :
    ∃ k : Int, 1 ≤ k ∧ k ≤ 2*B ∧ 30*L = 90*k ∧ (avg p z ys ≠ 0 ∨ avg p t ys ≠ 0) := by
  obtain ⟨k,x,hk,hb,eq,pat⟩ := periodic_pattern r mu mv L B pos short period
  refine ⟨k,hk,hb,eq,?_⟩
  have vals : ∀ y ∈ ys, z y = z x ∨ z y = z (x+50) := by
    intro y hy
    rcases pat y (sites y hy).1 (sites y hy).2 with e|e
    · exact .inl (cyc _ _ e)
    · exact .inr (cyc _ _ (by omega))
  have s := two_phase ys p z t (z x) (z (x+50)) inv vals
  have ne := apart x
  grind

/-- Convert the obstruction to the exact period cost compared with the
ordinary Knill--Laflamme optimum in the middle range. -/
theorem price (B : Nat) : 2*(2*B+1) = (3*B+2) + B := by omega

end SupportObstruction
