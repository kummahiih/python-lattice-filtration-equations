import LatticeFiltration.SupportFourier
import LatticeFiltration.SupportObstruction
import LatticeFiltration.SupportQuadrature

/-!
Cost of demanding mutually orthogonal images of the original errors.
Work on integer lifts of a cyclic register of length 30L. The hypotheses
isolate the local support layout, the usual complex exponential properties
and the sign of a cosine comparison. No gap bound is an input.
-/
namespace SupportPrice

open Lean.Grind
open SupportObstruction SupportQuadrature

variable {F : Type} [Field F] {r : Ray F} {bar : Conjugation r}
variable {L : Int} {B : Nat}

/-- For the complex numbers, χ j = exp(2π i j/(30L)). -/
structure Circle (bar : Conjugation r) (L : Int) where
  χ : Int → F
  zero : χ 0 = 1
  add : ∀ i j, χ (i+j) = χ i * χ j
  conj : ∀ i, bar.map (χ i) = χ (-i)
  primitive : ∀ i j, χ i = χ j ↔ (i-j) % (30*L) = 0

/-- Here u and v are exp(±iπ/w), w = 2B+1, B ≥ 1. The last condition
is the sign of 2 cos(π/w) - 2 cos(2πd/N) on the open complementary arc.
Both integer inequalities use N = 30L and avoid rounding. -/
structure Endpoint (g : Circle bar L) (B : Nat) where
  u : F
  v : F
  inv : u*v = 1
  distinct : u ≠ v
  root : u^(2*B+1) = -1
  forward : bar.map u = v
  backward : bar.map v = u
  outside : ∀ d : Int, 30*L < 2*(2*(B : Int)+1)*d →
    30*L < 2*(2*(B : Int)+1)*(30*L-d) →
    r.mem (u+v - (g.χ d + g.χ (-d))) ∧ g.χ d + g.χ (-d) ≠ u+v

/-- A normalized positive measure on the occupied sites of one word.
P gives their periodic lift to the integer line. -/
structure Rule (r : Ray F) (L : Int) (P : Int → Prop) where
  xs : List Int
  p : Int → F
  sites : ∀ y ∈ xs, 0 ≤ y ∧ P y
  lift : ∀ y, P y → ∀ m : Int, P (y + m*(30*L))
  norm : mean p (fun _ => 1) xs = 1
  pos : ∀ y ∈ xs, r.mem (p y) ∧ p y ≠ 0

variable {P : Int → Prop} (g : Circle bar L)

def Vanishing (q : Rule r L P) (B : Nat) : Prop :=
  Moments q.xs q.p g.χ (fun y => g.χ (-y)) (2*B)

theorem inverse (y : Int) : g.χ y * g.χ (-y) = 1 := by
  rw [← g.add, Int.add_right_neg, g.zero]

theorem frequency (y : Int) (k : Nat) : g.χ y ^ k = g.χ (y*(k : Int)) := by
  induction k with
  | zero => rw [Semiring.pow_zero, Int.natCast_zero, Int.mul_zero, g.zero]
  | succ k ih => rw [Semiring.pow_succ, ih, Int.natCast_succ, Int.mul_add, Int.mul_one, g.add]

/-- Rotate both positive and negative frequency tests about any center. -/
theorem rotate (q : Rule r L P) (mom : Vanishing g q B) (c : Int) :
    Moments q.xs q.p (fun y => g.χ (y-c)) (fun y => g.χ (-(y-c))) (2*B) := by
  intro k hk hk'
  obtain ⟨hp, hn⟩ := mom k hk hk'
  constructor
  · have eq : (fun y => g.χ (y-c)^k) = (fun y => g.χ (-c)^k * g.χ y^k) := by
      funext y
      rw [show y-c = -c+y by omega, g.add, CommSemiring.mul_pow]
    rw [eq, mean_scale, hp, Semiring.mul_zero]
  · have eq : (fun y => g.χ (-(y-c))^k) = (fun y => g.χ c^k * g.χ (-y)^k) := by
      funext y
      rw [show -(y-c) = c+ -y by omega, g.add, CommSemiring.mul_pow]
    rw [eq, mean_scale, hn, Semiring.mul_zero]

/-- An empty 60-site open interval centered at c leaves at least 30
steps on either side of every occupied residue after rotation. -/
theorem lifted_distance (q : Rule r L P) (pos : 0 < L)
    (c : Int) (empty : ∀ y, P y → y ≤ c-30 ∨ c+30 ≤ y)
    (y : Int) (hy : y ∈ q.xs) :
    30 ≤ (y-c) % (30*L) ∧ 30 ≤ 30*L - (y-c) % (30*L) := by
  let k := (y-c) / (30*L)
  have a := empty _ (q.lift y (q.sites y hy).2 (-k))
  have b := empty _ (q.lift y (q.sites y hy).2 (-k-1))
  rw [Int.neg_mul] at a
  rw [Int.sub_mul, Int.neg_mul, Int.one_mul] at b
  have div : (y-c) % (30*L) + k * (30*L) = y-c := Int.emod_add_ediv_mul _ _
  have l := Int.emod_nonneg (y-c) (by omega : 30*L ≠ 0)
  have h := Int.emod_lt_of_pos (y-c) (by omega : 0 < 30*L)
  omega

theorem reduced (y : Int) : g.χ (y % (30*L)) = g.χ y := by
  apply (g.primitive _ _).mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-(y / (30*L)), ?_⟩
  rw [Int.mul_neg]
  have h := Int.emod_add_mul_ediv y (30*L)
  omega

/-- Apply the covering theorem after rotating around a hypothetical gap.
The two angular inequalities follow from L < 2w and lifted_distance. -/
theorem mesh (e : Endpoint g B) (q : Rule r L P) (pos : 0 < L)
    (short : L < 2*(2*(B : Int)+1)) (mom : Vanishing g q B) : Mesh P := by
  intro x
  apply Classical.byContradiction
  intro absent
  let c := x+30
  have gap (y : Int) (hy : P y) : y ≤ c-30 ∨ c+30 ≤ y := by
    by_cases h : y ≤ x
    · left; omega
    by_cases h' : x+60 ≤ y
    · right; omega
    exact (absent ⟨y,hy,by omega,by omega⟩).elim
  have size (d : Int) (hd : 30 ≤ d) : 30*L < 2*(2*(B : Int)+1)*d := by
    have mul := Int.mul_le_mul_of_nonneg_left hd (by omega : 0 ≤ 2*(2*(B : Int)+1))
    omega
  refine covering_bound (2*B) r bar e.u e.v e.inv e.distinct e.root e.forward e.backward
    q.xs q.p (fun y => g.χ (y-c)) (fun y => g.χ (-(y-c))) q.norm
    (fun y _ => inverse g (y-c)) (fun y _ => g.conj (y-c)) q.pos ?_ (rotate g q mom c)
  intro y hy
  obtain ⟨lo, hi⟩ := lifted_distance q pos c gap y hy
  have outside := e.outside _ (size _ lo) (size _ hi)
  rw [← g.conj, reduced, g.conj] at outside
  exact outside


/-- The order of the k-th character is exactly 90 when N = 90k. -/
theorem period_90 (k : Nat) (hk : 0 < k) (reg : 30*L = 90*(k : Int)) (a b : Int) :
    g.χ a ^ k = g.χ b ^ k ↔ (a-b) % 90 = 0 := by
  rw [frequency, frequency, g.primitive, ← Int.sub_mul, reg]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h
    apply Int.emod_eq_zero_of_dvd
    refine ⟨m, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (by omega : (k : Int) ≠ 0)
    rw [Int.mul_comm (k : Int) (a-b), hm, Int.mul_comm 90 (k : Int), Int.mul_assoc]
  · intro h
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h
    apply Int.emod_eq_zero_of_dvd
    exact ⟨m, by rw [hm, Int.mul_assoc, Int.mul_comm m, ← Int.mul_assoc]⟩

/-- Two consecutive sign reversals at displacement 50 would give period
100, which is not a multiple of the exact order 90. -/
theorem nonantipodal (k : Nat) (hk : 0 < k) (reg : 30*L = 90*(k : Int)) (a : Int) :
    g.χ a ^ k + g.χ (a+50) ^ k ≠ 0 := by
  intro cancel
  have next : g.χ (a+50)^k + g.χ (a+100)^k = 0 := by
    have e := congrArg (fun z => z * g.χ 50 ^ k) cancel
    rw [Semiring.right_distrib, ← CommSemiring.mul_pow, ← CommSemiring.mul_pow,
      ← g.add, ← g.add, Semiring.zero_mul] at e
    rw [show a+100 = a+50+50 by omega]
    exact e
  have eq : g.χ a ^ k = g.χ (a+100)^k := by grind
  have bad := (period_90 g k hk reg a (a+100)).mp eq
  omega

theorem same_mean (xs : List Int) (p f : Int → F) : avg p f xs = mean p f xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [avg, mean, ih]

variable {U V : Int → Prop}

/-- At L < 2w, simultaneous vanishing of the tested nonconstant phase
moments forces both meshes. The support geometry then produces a specific
tested character for which one of those moments must be nonzero. -/
theorem orthogonal_bound (e : Endpoint g B) (pos : 0 < L)
    (layout : Layout U V) (left : Rule r L U) (right : Rule r L V)
    (um : Vanishing g left B) (vm : Vanishing g right B) :
    2*(2*(B : Int)+1) ≤ L := by
  by_cases short : L < 2*(2*(B : Int)+1)
  · exfalso
    have mu := mesh g e left pos short um
    have mv := mesh g e right pos short vm
    have cyc : ∀ x, V x → V (x+30*L) := by
      intro x hx
      simpa only [Int.one_mul] using right.lift x hx 1
    obtain ⟨k, _, hk, hb, reg, _⟩ :=
      periodic_pattern layout mu mv L B pos short cyc
    let j := k.toNat
    have jk : (j : Int) = k := Int.toNat_of_nonneg (by omega)
    have hj : 0 < j := by omega
    have order : 30*L = 90*(j : Int) := by omega
    have norm : avg right.p (fun _ => 1) right.xs = 1 := by
      rw [same_mean, right.norm]
    obtain ⟨_, _, _, _, nonzero⟩ := forced_moment layout mu mv L B pos short cyc
      right.xs right.sites right.p (fun y => g.χ y ^ j) (fun y => g.χ (-y) ^ j)
      norm (fun y _ => inverse_powers _ _ (inverse g y) j)
      (fun a b => (period_90 g j hj order a b).mpr) (nonantipodal g j hj order)
    have tested := vm j hj (by omega)
    rw [same_mean, same_mean, tested.1, tested.2] at nonzero
    exact nonzero.elim (fun h => h rfl) (fun h => h rfl)
  · omega


/-- Raw phase moment at a signed frequency. -/
def diagonal (q : Rule r L P) (d : Int) : F :=
  mean q.p (fun y => g.χ (y*d)) q.xs

theorem vanishing_of_diagonal (q : Rule r L P)
    (tests : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → d ≠ 0 → diagonal g q d = 0) :
    Vanishing g q B := by
  intro k hk hk'
  constructor
  · have e := tests k (by omega) (by omega) (by omega)
    rw [← e]
    apply mean_congr
    intro y _
    exact frequency g y k
  · have e := tests (-(k : Int)) (by omega) (by omega) (by omega)
    rw [← e]
    apply mean_congr
    intro y _
    rw [frequency, Int.neg_mul, Int.mul_neg]

/-- At every short feasible length, equality of the two phase diagonals
forces one common nonzero overlap at a nonzero signed frequency. -/
theorem compulsory_overlap (e : Endpoint g B) (pos : 0 < L)
    (short : L < 2*(2*(B : Int)+1))
    (layout : Layout U V) (left : Rule r L U) (right : Rule r L V)
    (matchPhase : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → diagonal g left d = diagonal g right d) :
    ∃ d : Int, -2*B ≤ d ∧ d ≤ 2*B ∧ d ≠ 0 ∧
      diagonal g left d = diagonal g right d ∧ diagonal g right d ≠ 0 := by
  apply Classical.byContradiction
  intro absent
  have vzero (d : Int) (lo : -2*B ≤ d) (hi : d ≤ 2*B) (nz : d ≠ 0) :
      diagonal g right d = 0 :=
    Classical.byContradiction (fun no => absent ⟨d, lo, hi, nz, matchPhase d lo hi, no⟩)
  have uzero (d : Int) (lo : -2*B ≤ d) (hi : d ≤ 2*B) (nz : d ≠ 0) :
      diagonal g left d = 0 := (matchPhase d lo hi).trans (vzero d lo hi nz)
  have bound := orthogonal_bound g e pos layout left right
    (vanishing_of_diagonal g left uzero) (vanishing_of_diagonal g right vzero)
  omega


/-! Bridge from the raw Weyl overlaps. -/
open SupportFourier

theorem conjugate_zero (b : Conjugation r) (x : F) : b.map x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have e := b.mul x x⁻¹
    rw [Field.mul_inv_cancel ne, b.one, h, Semiring.zero_mul] at e
    exact Field.zero_ne_one e.symm
  · intro h
    rw [h, b.zero]

theorem signed_frequency (i : Int) : g.χ 1 ^ i = g.χ i := by
  have positive (k : Nat) : g.χ 1 ^ (k : Int) = g.χ k := by
    rw [Field.zpow_natCast, frequency, Int.one_mul]
  match i with
  | (k : Nat) => exact positive k
  | -(k + 1 : Nat) =>
    rw [Field.zpow_neg, positive]
    exact (Field.eq_inv_of_mul_eq_one
      (show g.χ (-((k+1 : Nat) : Int)) * g.χ (k+1 : Nat) = 1 by
        rw [CommSemiring.mul_comm, inverse])).symm

variable {l : Nat} (γ : Circle bar (l : Int))

theorem primitive_root : distinctPowers (30*l) (γ.χ 1) := by
  constructor
  · intro bad
    have e := inverse γ 1
    rw [bad, Semiring.zero_mul] at e
    exact Field.zero_ne_one e
  · intro k pos lt h
    rw [frequency, Int.one_mul, ← γ.zero] at h
    have eq := (γ.primitive _ _).mp h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at eq
    omega

/-- Move a source and its target together into the finite summation
range at the source. Periodicity is needed for both words. -/
theorem lift_pair (N : Nat) (pos : 0 < N) (f h : Int → F)
    (pf : ∀ x k : Int, f (x+k*N) = f x)
    (ph : ∀ x k : Int, h (x+k*N) = h x)
    (d : Int) (noPair : ∀ x : Nat, x < N → f x = 0 ∨ h (x+d) = 0)
    (x : Int) (hx : f x ≠ 0) : h (x+d) = 0 := by
  let k := -(x/(N : Int))
  let m := (x % (N : Int)).toNat
  have lo := Int.emod_nonneg x (by omega : (N : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by omega : (N : Int) > 0)
  have eq : (m : Int) = x+k*N := by
    unfold m k
    rw [Int.toNat_of_nonneg lo, Int.neg_mul]
    have div := Int.emod_add_ediv_mul x (N : Int)
    omega
  have pair := noPair m (by unfold m; omega)
  rw [eq, pf, show x+k*N+d = x+d+k*N by omega, ph] at pair
  exact pair.resolve_left hx

def Periodic (l : Nat) (f : Int → F) : Prop :=
  ∀ x k : Int, f (x + k * (30*l : Nat)) = f x

def support (f : Int → F) (x : Int) : Prop := f x ≠ 0

/-- Raw comparison equations imply the complete layout on integer lifts.
For A≥7 only lags through 14 and diagonal equality at lag 10 are used. -/
theorem layout_of_tests (A : Nat) (ha : 7 ≤ A) (pos : 0 < l)
    (short : l < 2*(2*B+1)) (f h : Int → F)
    (pf : Periodic l f) (ph : Periodic l h)
    (u : ∀ x, f x ≠ 0 → x%6 = 3)
    (v : ∀ x, h x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (zero : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
      cross (30*l) (γ.χ 1) bar.map f h j d = 0)
    (diag : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      cross (30*l) (γ.χ 1) bar.map f f 10 d = cross (30*l) (γ.χ 1) bar.map h h 10 d) :
    Layout (support f) (support h) := by
  have sep := five_separation A B l (γ.χ 1) bar.map f h short
    (primitive_root γ) (conjugate_zero bar) u v zero
  have ten := five_ten B l (γ.χ 1) bar.map f h short
    (primitive_root γ) (conjugate_zero bar) u v diag
  refine ⟨u, v, ?_, ?_⟩
  · intro x y hx hy
    by_cases close : -14 ≤ x-y ∧ x-y ≤ 14
    · have eq := lift_pair (30*l) (by omega) f h pf ph (y-x)
        (sep (y-x) (by omega) (by omega)) x hx
      rw [show x+(y-x) = y by omega] at eq
      exact (hy eq).elim
    · omega
  · intro x hx hy
    exact hy (lift_pair (30*l) (by omega) h h ph ph 10 ten x hx)


section Occupied

variable [DecidableEq F]

/-- Exactly the nonzero sites, without duplication. -/
def occupied (f : Int → F) : Nat → List Int
  | 0 => []
  | n+1 => if f n = 0 then occupied f n else (n : Int) :: occupied f n

theorem occupied_sites (f : Int → F) (n : Nat) :
    ∀ x ∈ occupied f n, 0 ≤ x ∧ support f x := by
  induction n with
  | zero => simp [occupied]
  | succ n ih =>
    rw [occupied]
    split
    · exact ih
    · rename_i hn
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst x
        exact ⟨by omega,hn⟩
      · exact ih x e

def mass (bar : Conjugation r) (f : Int → F) (x : Int) : F := f x * bar.map (f x)

theorem occupied_sum (f : Int → F) (n : Nat) (d : Int) :
    mean (mass bar f) (fun y => g.χ (y*d)) (occupied f n) =
    cross n (g.χ 1) bar.map f f 0 d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [occupied, cross, total]
    unfold cross at ih
    rw [← ih, Int.add_zero, signed_frequency, Int.mul_comm d]
    split
    · rename_i hn
      rw [hn, Semiring.zero_mul, Semiring.zero_mul, AddCommMonoid.add_zero]
    · rw [mean, AddCommMonoid.add_comm]
      rfl

/-- Turn the normalized word into an explicit positive quadrature rule. -/
def wordRule (f : Int → F) (pf : Periodic l f)
    (norm : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 1) : Rule r (l : Int) (support f) where
  xs := occupied f (30*l)
  p := mass bar f
  sites := occupied_sites f _
  lift := by
    intro x hx k
    unfold Periodic at pf
    have e := pf x k
    rw [Int.natCast_mul, Int.cast_ofNat_Int] at e
    unfold support
    rw [e]
    exact hx
  norm := by
    rw [← occupied_sum γ f (30*l) 0] at norm
    simpa only [Int.mul_zero, γ.zero] using norm
  pos := by
    intro x hx
    have occ := (occupied_sites f _ x hx).2
    exact ⟨bar.norm _, fun bad =>
      occ ((conjugate_zero bar _).mp ((Field.of_mul_eq_zero bad).resolve_left occ))⟩

theorem word_diagonal (f : Int → F) (pf : Periodic l f)
    (norm : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 1) (d : Int) :
    diagonal γ (wordRule γ f pf norm) d = cross (30*l) (γ.χ 1) bar.map f f 0 d :=
  occupied_sum γ f _ d

end Occupied


/-- The portion of the normalized Knill--Laflamme tests needed in this
argument. Exact support is not assumed. -/
structure Tests (γ : Circle bar (l : Int)) (A B : Nat) (f h : Int → F) : Prop where
  leftPeriod : Periodic l f
  rightPeriod : Periodic l h
  leftMask : ∀ x, f x ≠ 0 → x%6 = 3
  rightMask : ∀ x, h x ≠ 0 → x%30 = 5 ∨ x%30 = 25
  norm : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 1
  mixed : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross (30*l) (γ.χ 1) bar.map f h j d = 0
  matchDiag : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross (30*l) (γ.χ 1) bar.map f f j d = cross (30*l) (γ.χ 1) bar.map h h j d

/-- A nonzero common diagonal is necessary at every feasible length
strictly below 2w if A≥7. This starts with the original overlap sums,
not a layout, a mesh bound or assumed quadrature identities. -/
theorem raw_compulsory_overlap (e : Endpoint γ B) (A : Nat) (ha : 7 ≤ A)
    (pos : 0 < l) (short : l < 2*(2*B+1)) (f h : Int → F)
    (tests : Tests γ A B f h) :
    ∃ d : Int, -2*B ≤ d ∧ d ≤ 2*B ∧ d ≠ 0 ∧
      cross (30*l) (γ.χ 1) bar.map f f 0 d = cross (30*l) (γ.χ 1) bar.map h h 0 d ∧
      cross (30*l) (γ.χ 1) bar.map h h 0 d ≠ 0 := by
  classical
  have layout := layout_of_tests γ A ha pos short f h tests.leftPeriod tests.rightPeriod
    tests.leftMask tests.rightMask tests.mixed
    (fun d => tests.matchDiag 10 d (by omega) (by omega))
  have norm := (tests.matchDiag 0 0 (by omega) (by omega) (by omega) (by omega)).symm.trans
    tests.norm
  have matchPhase : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      diagonal γ (wordRule γ f tests.leftPeriod tests.norm) d =
      diagonal γ (wordRule γ h tests.rightPeriod norm) d := by
    intro d lo hi
    rw [word_diagonal, word_diagonal]
    exact tests.matchDiag 0 d (by omega) (by omega) lo hi
  obtain ⟨d, lo, hi, nz, same, nonzero⟩ :=
    compulsory_overlap γ e (by omega) (by omega) layout _ _ matchPhase
  rw [word_diagonal, word_diagonal] at same
  rw [word_diagonal] at nonzero
  exact ⟨d, lo, hi, nz, same, nonzero⟩

/-- Orthogonal raw errors require L ≥ 2(2B+1). Vanishing of just the
nonzero tested phase moments of the second word suffices. -/
theorem raw_orthogonal_bound (e : Endpoint γ B) (A : Nat) (ha : 7 ≤ A)
    (pos : 0 < l) (f h : Int → F) (tests : Tests γ A B f h)
    (orthogonal : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*l) (γ.χ 1) bar.map h h 0 d = 0) : 2*(2*B+1) ≤ l := by
  by_cases short : l < 2*(2*B+1)
  · obtain ⟨d, lo, hi, nz, _, ne⟩ := raw_compulsory_overlap γ e A ha pos short f h tests
    exact (ne (orthogonal d lo hi nz)).elim
  · omega

/-- A normalized word has an occupied site in the finite register. -/
theorem witness (f : Int → F)
    (norm : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 1) :
    ∃ x : Nat, x < 30*l ∧ f x ≠ 0 := by
  apply Classical.byContradiction
  intro absent
  have zero : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 0 := by
    apply total_zero
    intro x hx
    have e : f x = 0 := Classical.byContradiction fun h => absent ⟨x,hx,h⟩
    rw [e, Semiring.zero_mul, Semiring.zero_mul]
  exact Field.zero_ne_one (zero.symm.trans norm)

/-- B=0 requires no auxiliary angle. In a single period every two odd
sites are within 14 steps of one another, including across the boundary. -/
theorem zero_phase_bound (A : Nat) (ha : 7 ≤ A)
    (pos : 0 < l) (f h : Int → F) (tests : Tests γ A 0 f h) : 2 ≤ l := by
  by_cases small : l < 2
  · have one : l = 1 := by omega
    subst l
    have layout := layout_of_tests (B := 0) γ A ha pos (by decide) f h
      tests.leftPeriod tests.rightPeriod tests.leftMask tests.rightMask tests.mixed
      (fun d => tests.matchDiag 10 d (by omega) (by omega))
    have norm := (tests.matchDiag 0 0 (by omega) (by omega) (by omega) (by omega)).symm.trans
      tests.norm
    obtain ⟨x, xl, fx⟩ := witness γ f tests.norm
    obtain ⟨y, yl, hy⟩ := witness γ h norm
    have u := tests.leftMask x fx
    have v := tests.rightMask y hy
    have base := layout.sep x y fx hy
    have next (k : Int) := layout.sep x (y + k*(30*1 : Nat)) fx
      (by unfold support; rw [tests.rightPeriod]; exact hy)
    have m := next (-1)
    have p := next 1
    norm_cast at m p
    omega
  · omega

/-- At the minimum 3B+2, B≥1, the common phase block has a nonzero
off-diagonal entry. The frequency is exhibited existentially. -/
theorem minimum_overlap (e : Endpoint γ B) (A : Nat) (ha : 7 ≤ A)
    (phase : 0 < B) (length : l = 3*B+2) (f h : Int → F)
    (tests : Tests γ A B f h) :
    ∃ d : Int, -2*B ≤ d ∧ d ≤ 2*B ∧ d ≠ 0 ∧
      cross (30*l) (γ.χ 1) bar.map f f 0 d = cross (30*l) (γ.χ 1) bar.map h h 0 d ∧
      cross (30*l) (γ.χ 1) bar.map h h 0 d ≠ 0 :=
  raw_compulsory_overlap γ e A ha (by omega) (by omega) f h tests

end SupportPrice
