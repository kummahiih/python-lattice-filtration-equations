import LatticeFiltration.SampledFilter
import Std.Tactic
import Init.Data.Rat.Lemmas

/-!
DSP II. Soundness statements for the signal interpretation of a wired equation.
A guard buys one more sample of agreement. A commuting square buys equality
of all emitted words and transports the final state. Neither statement gives
a graph rewrite or an isomorphism of integer grids.
-/
namespace LatticeFiltration.FilterEquations

section Feedback

variable {A : Type}

/-- Signals start at time zero. Only the first n samples are observed. -/
def Agree (n : Nat) (x y : Nat → A) : Prop := ∀ i, i < n → x i = y i

/-- Strict causality in the unknown signal, with the external drive fixed. -/
def Guarded (F : (Nat → A) → Nat → A) : Prop :=
  ∀ n y z, Agree n y z → Agree (n+1) (F y) (F z)

def iterate (F : (Nat → A) → Nat → A) : Nat → (Nat → A) → Nat → A
  | 0, y => y
  | n+1, y => F (iterate F n y)

variable {F : (Nat → A) → Nat → A}

/-- Unfolding n times removes all dependence on the seed on this prefix. -/
theorem forget_seed (h : Guarded F) (n : Nat) (y z : Nat → A) :
    Agree n (iterate F n y) (iterate F n z) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih => exact h n _ _ ih

private theorem iterate_add (F : (Nat → A) → Nat → A) (m n : Nat) (y : Nat → A) :
    iterate F (m+n) y = iterate F n (iterate F m y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, iterate, ih, iterate]

/-- Diagonal of finite unfoldings. No analytic limit is taken. -/
def solution (F : (Nat → A) → Nat → A) (y : Nat → A) (i : Nat) : A :=
  iterate F (i+1) y i

theorem stable_prefix (h : Guarded F) (n : Nat) (y z : Nat → A) :
    Agree n (iterate F n y) (solution F z) := by
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k, n = k + (i+1) := ⟨n-(i+1), by omega⟩
  rw [hk, iterate_add]
  exact forget_seed h (i+1) _ z i (by omega)

theorem fixed (h : Guarded F) (y : Nat → A) :
    F (solution F y) = solution F y := by
  funext i
  exact (h i _ _ (stable_prefix h i y y) i (by omega)).symm

theorem unique (h : Guarded F) (y z : Nat → A) (hz : F z = z) :
    z = solution F y := by
  have stable (n : Nat) : iterate F n z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate, ih, hz]
  funext i
  have he := stable_prefix h (i+1) z y i (by omega)
  rwa [stable] at he

end Feedback

abbrev Signal := Nat → Rat

/-- Scaled unit delay aD with zero prehistory. -/
def lag (a : Rat) (y : Signal) : Signal
  | 0 => 0
  | i+1 => a * y i

def feedback (a : Rat) (x y : Signal) (i : Nat) : Rat := x i + lag a y i

def residual (a : Rat) (y : Signal) (i : Nat) : Rat := y i - lag a y i

theorem lag_guarded (a : Rat) : Guarded (lag a) := by
  intro n y z hy i hi
  cases i with
  | zero => rfl
  | succ i => rw [lag, lag, hy i (by omega)]

theorem feedback_guarded (a : Rat) (x : Signal) : Guarded (feedback a x) := by
  intro n y z hy i hi
  rw [feedback, feedback, lag_guarded a n y z hy i hi]

theorem nilpotent (a : Rat) (n : Nat) (y : Signal) :
    Agree n (iterate (lag a) n y) (fun _ => 0) := by
  have hz : iterate (lag a) n (fun _ => 0) = (fun _ => 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate, ih]
      funext i
      cases i with
      | zero => rfl
      | succ i => exact Rat.mul_zero _
  exact hz ▸ forget_seed (lag_guarded a) n y (fun _ => 0)

/-- I + aD + ... + (aD)^(n-1), with the empty sum at n = 0. -/
def neumann (a : Rat) (x : Signal) : Nat → Signal
  | 0 => fun _ => 0
  | n+1 => fun i => neumann a x n i + iterate (lag a) n x i

private theorem split_drive (a : Rat) (x y : Signal) (n : Nat) (i : Nat) :
    iterate (feedback a x) n y i =
      iterate (feedback a x) n (fun _ => 0) i + iterate (lag a) n y i := by
  induction n generalizing i with
  | zero => exact (Rat.zero_add _).symm
  | succ n ih =>
    cases i with
    | zero => simp [iterate, feedback, lag, Rat.add_zero]
    | succ i =>
      simp only [iterate, feedback, lag]
      rw [ih, Rat.mul_add, Rat.add_assoc]

/-- Symbolic elimination by finite substitution is exactly a polynomial. -/
theorem unfold_eq (a : Rat) (x : Signal) (n : Nat) :
    iterate (feedback a x) n (fun _ => 0) = neumann a x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have init : iterate (feedback a x) 1 (fun _ => 0) = x := by
      funext i
      cases i <;> simp [iterate, feedback, lag, Rat.add_zero, Rat.mul_zero]
    funext i
    rw [Nat.add_comm n 1, iterate_add, init, split_drive, ih, Nat.add_comm 1 n]
    rfl

theorem left_inverse (a : Rat) (y : Signal) (n : Nat) :
    Agree n (neumann a (residual a y) n) y := by
  have hy : feedback a (residual a y) y = y := by
    funext i
    simp only [feedback, residual, Rat.sub_add_cancel]
  rw [← unfold_eq]
  have h := feedback_guarded a (residual a y)
  have he := stable_prefix h n (fun _ => 0) y
  rwa [← unique h y y hy] at he

theorem right_inverse (a : Rat) (x : Signal) (n : Nat) :
    Agree n (residual a (neumann a x n)) x := by
  rw [← unfold_eq]
  have h := feedback_guarded a x
  have hp := stable_prefix h n (fun _ => 0) (fun _ => 0)
  intro i hi
  have he := congrFun (fixed h (fun _ => 0)) i
  rw [feedback] at he
  rw [residual, hp i hi, lag_guarded a n _ _ hp i (by omega), ← he]
  exact Rat.add_sub_cancel

/-- The guarded zero-initialized recurrence is shift-equivariant. -/
def response (a b : Rat) (x : Signal) : Signal :=
  solution (feedback a (fun i => b * x i)) (fun _ => 0)

theorem response_delay (a b : Rat) (x : Signal) :
    response a b (lag 1 x) = lag 1 (response a b x) := by
  apply Eq.symm
  apply unique (feedback_guarded a _) (fun _ => 0)
  funext i
  cases i with
  | zero => simp [feedback, lag, Rat.add_zero]
  | succ i =>
    have he : b * x i + lag a (response a b x) i = response a b x i :=
      congrFun (fixed (feedback_guarded a (fun j => b*x j)) (fun _ => 0)) i
    rw [feedback, lag, lag, lag, Rat.one_mul, Rat.one_mul, ← he]
    cases i <;> simp [lag, Rat.one_mul]

section Machines

variable {X Y S R U : Type}

def transport (T : S → R) (p : S × Y) : R × Y := (T p.1, p.2)

/-- State map on an open machine, fixing both input and output types. -/
def Commutes (δ : S → X → S × Y) (ε : R → X → R × Y) (T : S → R) : Prop :=
  ∀ s x, transport T (δ s x) = ε (T s) x

def run (δ : S → X → S × Y) (s : S) : List X → S × List Y
  | [] => (s, [])
  | x :: xs =>
    let p := δ s x
    let r := run δ p.1 xs
    (r.1, p.2 :: r.2)

variable {δ : S → X → S × Y} {ε : R → X → R × Y} {T : S → R}

theorem Commutes.comp {η : U → X → U × Y} {V : R → U}
    (h : Commutes δ ε T) (k : Commutes ε η V) : Commutes δ η (V ∘ T) := by
  intro s x
  rw [Function.comp_apply, ← k, ← h]
  rfl

/-- All outputs agree, including for nonzero corresponding initial states. -/
theorem Commutes.word (h : Commutes δ ε T) (s : S) (xs : List X) :
    transport T (run δ s xs) = run ε (T s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run, run, ← h]
    simp only [transport]
    rw [← ih]
    rfl

end Machines

abbrev State := Rat × Rat

/-- The second section consumes the *new* first coordinate. Emit new v. -/
def cascade (a b : Rat) (s : State) (x : Rat) : State × Rat :=
  let u := a*s.1 + (1-a)*x
  let v := b*s.2 + (1-b)*u
  ((u,v),v)

/-- The output-only question can be posed without a state map. -/
def Matches (a b : Rat) (s t : State) : Prop :=
  (cascade a b s 0).2 = (cascade b a t 0).2 ∧ a*b*s.2 = a*b*t.2

private theorem next_match {a b : Rat} {s t : State} (h : Matches a b s t) (x : Rat) :
    (cascade a b s x).2 = (cascade b a t x).2 ∧
      Matches a b (cascade a b s x).1 (cascade b a t x).1 := by
  simp only [Matches, cascade] at h ⊢
  grind

/-- Two zero-input samples suffice to decide agreement for *all* future
input words. No division by a pole, so this also handles lost modes. -/
theorem observable_iff (a b : Rat) (s t : State) :
    (∀ xs, (run (cascade a b) s xs).2 = (run (cascade b a) t xs).2) ↔
      Matches a b s t := by
  constructor
  · intro h
    have he := h [0,0]
    simp only [run, List.cons.injEq, cascade, Matches] at he ⊢
    grind
  · intro h xs
    induction xs generalizing s t with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨eq,h'⟩ := next_match h x
      simp only [run, eq, ih _ _ h']

theorem zero_outputs (a b : Rat) (xs : List Rat) :
    (run (cascade a b) (0,0) xs).2 = (run (cascade b a) (0,0) xs).2 := by
  apply (observable_iff a b (0,0) (0,0)).mpr _ xs
  simp [Matches, cascade, Rat.add_zero]

def swap (t : Rat) (s : State) : State := (s.2 + t*(s.1-s.2), s.2)

theorem swap_compose (t r : Rat) (s : State) :
    swap r (swap t s) = swap (r*t) s := by
  simp only [swap, Prod.mk.injEq, and_true]
  grind

/-- One scalar discrepancy controls both state errors and the output error. -/
theorem defect (a b t u v x : Rat) :
    let d := a*(1-b) - t*(b*(1-a))
    let l := transport (swap t) (cascade a b (u,v) x)
    let r := cascade b a (swap t (u,v)) x
    l.1.1 - r.1.1 = d*(u-x) ∧ l.1.2 - r.1.2 = d*(u-v) := by
  simp only [transport, swap, cascade]
  constructor <;> grind

/-- A necessary and sufficient scalar equation, even at degenerate poles. -/
theorem swap_iff (a b t : Rat) :
    Commutes (cascade a b) (cascade b a) (swap t) ↔ t*(b*(1-a)) = a*(1-b) := by
  constructor
  · intro h
    have e := (defect a b t 1 0 0).1
    rw [h] at e
    grind
  · intro h s x
    obtain ⟨u,v⟩ := s
    obtain ⟨hu,hv⟩ := defect a b t u v x
    rw [h] at hu hv
    apply Prod.ext
    · exact Prod.ext (by grind) (by grind)
    · change (transport (swap t) (cascade a b (u,v) x)).1.2 =
        (cascade b a (swap t (u,v)) x).1.2
      grind

/-- Even allowing nonlinear maps cannot rescue an inconsistent scalar
equation. At b = 0, two inputs reach the same state but would require
different images unless a = 0. -/
theorem square_exists_iff (a b : Rat) :
    (∃ T, Commutes (cascade a b) (cascade b a) T) ↔
      ∃ t, t*(b*(1-a)) = a*(1-b) := by
  constructor
  · rintro ⟨T,h⟩
    by_cases hb : b = 0
    · subst b
      have reach : cascade a 0 (a-1,0) a = cascade a 0 (0,0) 0 := by
        simp only [cascade, Prod.mk.injEq]
        grind
      have he := h (a-1,0) a
      rw [reach, h] at he
      have hf := congrArg (fun z => z.1.1) he
      simp only [cascade] at hf
      exact ⟨0, by grind⟩
    · have reach : cascade a b (b,b-1) b = ((b,0),0) := by
        simp only [cascade, Prod.mk.injEq]
        grind
      have he := h (b,b-1) b
      rw [reach] at he
      have hv : (T (b,0)).2 = 0 :=
        (congrArg (fun z => z.1.2) he).trans (congrArg Prod.snd he).symm
      have hu := congrArg Prod.snd (h (b,0) 0)
      simp only [transport, cascade, hv] at hu
      have ht := Rat.div_mul_cancel (a := (T (b,0)).1) hb
      exact ⟨(T (b,0)).1/b, by grind⟩
  · rintro ⟨t,ht⟩
    exact ⟨swap t,(swap_iff a b t).mpr ht⟩

/-- Full output and state commutation forces the displayed swap on every
state. No linearity, injectivity, or distinguished initial state is assumed. -/
theorem swap_unique {a b : Rat} (hb : b ≠ 0) (ha : 1-a ≠ 0)
    {T : State → State} (h : Commutes (cascade a b) (cascade b a) T) :
    T = swap (a*(1-b)/(b*(1-a))) := by
  have preserve (u v : Rat) : (T (u,v)).2 = v := by
    let w := (v-(1-b)*u)/b
    have hw : b*w = v-(1-b)*u := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel hb
    have reach : cascade a b (u,w) u = ((u,v),v) := by
      simp only [cascade, Prod.mk.injEq]
      grind
    have he := h (u,w) u
    rw [reach] at he
    exact (congrArg (fun z => z.1.2) he).trans (congrArg Prod.snd he).symm
  funext s
  obtain ⟨u,v⟩ := s
  refine Prod.ext ?_ (preserve u v)
  have he := congrArg Prod.snd (h (u,v) 0)
  simp only [transport, cascade, preserve] at he
  have hn : b*(1-a) ≠ 0 := by grind
  have ht := Rat.div_mul_cancel (a := a*(1-b)) hn
  simp only [swap]
  grind

open LatticeFiltration.SampledFilter

def grid (u v : Int) : State := (u,v)

/-- Integral graph of the reduced rational swap p/q. In difference
coordinates the source and target restrictions are qℤ and pℤ. -/
theorem grid_iff {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    (u v w z : Int) :
    swap (p/(q : Rat)) (grid u v) = grid w z ↔
      v = z ∧ ∃ k : Int, u = v + q*k ∧ w = v + p*k := by
  have hn : (q : Rat) ≠ 0 := by simpa using hq
  have he := Rat.div_mul_cancel (a := (p : Rat)) hn
  have clear : (v : Rat) + p/(q : Rat)*(u-(v : Rat)) = w ↔
      p*(u-v) = q*(w-v) := by
    rw [← Rat.intCast_inj]
    simp only [Rat.intCast_mul, Rat.intCast_sub]
    constructor <;> intro hx <;> grind
  simp only [swap, grid, Prod.mk.injEq, Rat.intCast_inj, clear]
  constructor
  · rintro ⟨eq, rfl⟩
    obtain ⟨a,b,hab⟩ := h
    refine ⟨rfl, a*(w-v)+b*(u-v), ?_, ?_⟩ <;> grind
  · rintro ⟨rfl, k, rfl, rfl⟩
    exact ⟨by grind, rfl⟩

theorem grid_domain {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    (u v : Int) :
    (∃ w z, swap (p/(q : Rat)) (grid u v) = grid w z) ↔ q ∣ u-v := by
  simp only [grid_iff h hq, Int.dvd_def]
  constructor
  · rintro ⟨w,z,_,k,hu,_⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨v+p*k,v,rfl,k,by omega,rfl⟩

theorem grid_range {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    (w z : Int) :
    (∃ u v, swap (p/(q : Rat)) (grid u v) = grid w z) ↔ p ∣ w-z := by
  simp only [grid_iff h hq, Int.dvd_def]
  constructor
  · rintro ⟨u,v,rfl,k,_,hw⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨z+q*k,z,rfl,k,rfl,by omega⟩

section Braid

abbrev Triple := Rat × State

def leftSwap (t : Rat) (s : Triple) : Triple := ((swap t (s.1,s.2.1)).1,s.2)

def rightSwap (t : Rat) (s : Triple) : Triple := (s.1,swap t s.2)

/-- The three adjacent swaps reversing three sections obey a braid law.
The long swap uses the product of successive odds ratios. -/
theorem braid (t r : Rat) (s : Triple) :
    leftSwap r (rightSwap (t*r) (leftSwap t s)) =
      rightSwap t (leftSwap (t*r) (rightSwap r s)) := by
  simp only [leftSwap, rightSwap, swap, Prod.mk.injEq]
  grind

def tripleGrid (u v w : Int) : Triple := (u,v,w)

def OnGrid (s : Triple) : Prop := ∃ u v w, s = tripleGrid u v w

def Passes (A B C : Triple → Triple) (s : Triple) : Prop :=
  OnGrid (A s) ∧ OnGrid (B (A s)) ∧ OnGrid (C (B (A s)))

/-- Poles 1/3, 1/2, 1/5. Equal total maps, distinct domains when a rewrite
must remain on the integer grid after every adjacent swap. -/
theorem braid_guards (u v w : Int) :
    let s := tripleGrid u v w
    Passes (rightSwap 4) (leftSwap 2) (rightSwap (1/2)) s ∧
    (Passes (leftSwap (1/2)) (rightSwap 2) (leftSwap 4) s ↔ 2 ∣ u-v) := by
  let s := tripleGrid u v w
  let y := w+4*(v-w)
  have he : (1/2 : Rat)*2 = 1 := Rat.div_mul_cancel (by grind)
  have hr : Passes (rightSwap 4) (leftSwap 2) (rightSwap (1/2)) s := by
    refine ⟨⟨u,y,w,?_⟩, ⟨y+2*(u-y),y,w,?_⟩, ⟨y+2*(u-y),w+2*(v-w),w,?_⟩⟩ <;>
      simp only [s, y, tripleGrid, leftSwap, rightSwap, swap, Prod.mk.injEq,
        Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_ofNat] <;> grind
  refine ⟨hr, ?_⟩
  constructor
  · rintro ⟨⟨a,b,c,h⟩,_⟩
    have hc : CoprimeWitness 1 2 := ⟨1,0,by decide⟩
    apply (grid_domain hc (by decide) u v).mp
    exact ⟨a,b,congrArg (fun z => (z.1,z.2.1)) h⟩
  · rintro ⟨k,hk⟩
    have endEq := braid (1/2) 4 s
    rw [show (1/2 : Rat)*4 = 2 by grind] at endEq
    refine ⟨⟨v+k,v,w,?_⟩, ⟨v+k,w+2*(v-w),w,?_⟩, endEq.symm ▸ hr.2.2⟩ <;>
      rw [show u = v+2*k by omega] <;>
      simp only [tripleGrid, leftSwap, rightSwap, swap, Prod.mk.injEq,
        Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_ofNat] <;> grind

end Braid

section Endpoint

/-! DSP I numerator coordinates use newest-first lists. We reverse exactly
once when comparing with the chronological machine. Both states start at 0. -/

def samples (xs : List Int) : List Rat := xs.map (fun x : Int => (x : Rat))

def Integral (ys : List Rat) : Prop := ∃ xs : List Int, ys = samples xs

def lastValue (ys : List Rat) := ys.headD 0

def history (a : Rat) : List Rat → List Rat
  | [] => []
  | x :: xs =>
    let ys := history a xs
    (a*lastValue ys + (1-a)*x) :: ys

private theorem run_snoc {X Y S : Type} (δ : S → X → S × Y) (s : S)
    (xs : List X) (x : X) :
    (run δ s (xs ++ [x])).1 = (δ (run δ s xs).1 x).1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih => exact ih (δ s y).1

theorem final_state (a b : Rat) (xs : List Rat) :
    (run (cascade a b) (0,0) xs.reverse).1 =
      (lastValue (history a xs), lastValue (history b (history a xs))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, run_snoc, ih]
    rfl

private theorem cleared {p q : Int} (hq : q ≠ 0) (xs : List Int) :
    ((q^xs.length : Int) : Rat) * lastValue (history (p/(q : Rat)) (samples xs)) =
      (((q-p) * numerator p q xs : Int) : Rat) := by
  induction xs with
  | nil => simp [numerator, samples, lastValue, history]
  | cons x xs ih =>
    have hn : (q : Rat) ≠ 0 := by simpa using hq
    have he := Rat.div_mul_cancel (a := (p : Rat)) hn
    rw [List.length_cons, Int.pow_succ, numerator]
    change (((q^xs.length)*q : Int) : Rat) *
      (p/(q : Rat)*lastValue (history (p/(q : Rat)) (samples xs)) +
        (1-p/(q : Rat))*x) = _
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub] at ih ⊢
    grind

private theorem integral_of_image {p q : Int} (hq : q ≠ 0) {xs : List Int} {z : Int}
    (h : InImage p q xs z) :
    let ys := history (p/(q : Rat)) (samples xs)
    Integral ys ∧ lastValue ys = (((q-p)*z : Int) : Rat) := by
  induction xs generalizing z with
  | nil =>
    change z = 0 at h
    exact ⟨⟨[],rfl⟩, by simp [h, history, samples, lastValue]⟩
  | cons x xs ih =>
    obtain ⟨w, hw, hx⟩ := h
    obtain ⟨⟨zs, hz⟩, hl⟩ := ih hw
    have hn : (q : Rat) ≠ 0 := by simpa using hq
    have he := Rat.div_mul_cancel (a := (p : Rat)) hn
    have step : p/(q : Rat)*lastValue (history (p/(q : Rat)) (samples xs)) +
        (1-p/(q : Rat))*x = (((q-p)*z : Int) : Rat) := by
      rw [hl, hx]
      simp only [Rat.intCast_mul, Rat.intCast_sub]
      grind
    refine ⟨⟨(q-p)*z :: zs, ?_⟩, step⟩
    have hh := congr (congrArg List.cons step) hz
    exact hh

theorem history_integral {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    {xs : List Rat} (hx : Integral xs) {u : Int}
    (hu : lastValue (history (p/(q : Rat)) xs) = u) :
    Integral (history (p/(q : Rat)) xs) := by
  obtain ⟨ws,rfl⟩ := hx
  have he := cleared (p := p) hq ws
  rw [hu, ← Rat.intCast_mul, Rat.intCast_inj] at he
  obtain ⟨z,hz⟩ := (terminal_iff h hq ws).mp ⟨u,he.symm⟩
  exact (integral_of_image hq hz).1

private theorem endpoint_integral {ys : List Rat} (hy : Integral ys) :
    ∃ u : Int, lastValue ys = u := by
  obtain ⟨xs,rfl⟩ := hy
  cases xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs => exact ⟨x,rfl⟩

/-- Both final coordinates certify both histories, even with repeated poles.
The second use of the endpoint criterion requires the entire first history. -/
theorem cascade_terminal_iff {p q r s : Int} (hp : CoprimeWitness p q) (hq : q ≠ 0)
    (hr : CoprimeWitness r s) (hs : s ≠ 0) (xs : List Int) :
    let a := p/(q : Rat)
    let b := r/(s : Rat)
    let ys := history a (samples xs)
    (∃ u v, (run (cascade a b) (0,0) (samples xs).reverse).1 = grid u v) ↔
      Integral ys ∧ Integral (history b ys) := by
  dsimp only
  rw [final_state]
  constructor
  · rintro ⟨u,v,huv⟩
    have hy := history_integral hp hq ⟨xs,rfl⟩ (u := u) (congrArg Prod.fst huv)
    exact ⟨hy,history_integral hr hs hy (u := v) (congrArg Prod.snd huv)⟩
  · rintro ⟨hy,hz⟩
    obtain ⟨u,hu⟩ := endpoint_integral hy
    obtain ⟨v,hv⟩ := endpoint_integral hz
    exact ⟨u,v,Prod.ext hu hv⟩

end Endpoint

section Pivots

/-- A record has length n. Its representative beyond n is immaterial. -/
def ShiftStable (n : Nat) (L : Signal → Prop) : Prop :=
  ∀ x, L x → ∃ y, L y ∧ Agree n y (lag 1 x)

def Pivot (L : Signal → Prop) (j : Nat) (r : Rat) : Prop :=
  ∃ x, L x ∧ (∀ i, i < j → x i = 0) ∧ x j = r

def Generated (L : Signal → Prop) (j : Nat) (d : Rat) : Prop :=
  ∀ r, Pivot L j r ↔ ∃ k : Int, r = d*k

variable {n j : Nat} {L : Signal → Prop}

/-- Delay a witness. This implication does not need additivity or full rank. -/
theorem pivot_inclusion (h : ShiftStable n L) (hj : j+1 < n) {r : Rat}
    (hr : Pivot L j r) : Pivot L (j+1) r := by
  obtain ⟨x,hx,hz,he⟩ := hr
  obtain ⟨y,hy,hs⟩ := h x hx
  refine ⟨y,hy,?_,?_⟩
  · intro i hi
    rw [hs i (by omega)]
    cases i with
    | zero => rfl
    | succ i => rw [lag, Rat.one_mul, hz i (by omega)]
  · rw [hs _ hj, lag, Rat.one_mul, he]

/-- Given positive generators, every strict decrease is by an integer factor. -/
theorem pivot_step (h : ShiftStable n L) (hj : j+1 < n)
    {d e : Rat} (hd : 0 < d) (he : 0 < e)
    (gd : Generated L j d) (ge : Generated L (j+1) e) :
    e ≤ d ∧ ∃ k : Int, 1 ≤ k ∧ d = e*k := by
  have hp := (gd d).mpr ⟨1,by simp⟩
  obtain ⟨k,hk⟩ := (ge d).mp (pivot_inclusion h hj hp)
  have hkpos : 0 < k := by
    apply Rat.intCast_pos.mp
    apply (Rat.mul_lt_mul_left he).mp
    rw [Rat.mul_zero, ← hk]
    exact hd
  refine ⟨?_, k, by omega, hk⟩
  have hle : (1 : Rat) ≤ k := (Rat.intCast_le_intCast (a := 1) (b := k)).mpr (by omega)
  have step := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt he)
  rwa [Rat.mul_one, ← hk] at step

theorem pivot_divides (h : ShiftStable n L) (hj : j+1 < n)
    {d e : Int} (hd : 0 < d) (he : 0 < e)
    (gd : Generated L j d) (ge : Generated L (j+1) e) :
    e ≤ d ∧ e ∣ d := by
  obtain ⟨hle,k,_,hk⟩ := pivot_step h hj (Rat.intCast_pos.mpr hd)
    (Rat.intCast_pos.mpr he) gd ge
  rw [← Rat.intCast_mul, Rat.intCast_inj] at hk
  exact ⟨Rat.intCast_le_intCast.mp hle,k,hk⟩

def IntegralPrefix (n : Nat) (x : Signal) : Prop :=
  ∀ i, i < n → ∃ z : Int, x i = z

private theorem delayed_integral {x y : Signal} (hx : IntegralPrefix n x)
    (hy : Agree n y (lag 1 x)) : IntegralPrefix n y := by
  intro i hi
  rw [hy i hi]
  cases i with
  | zero => exact ⟨0,rfl⟩
  | succ i =>
    rw [lag, Rat.one_mul]
    exact hx i (by omega)

variable {I : Type}

def Admissible (n : Nat) (F : I → Signal → Signal) (x : Signal) : Prop :=
  IntegralPrefix n x ∧ ∀ k, IntegralPrefix n (F k x)

/-- A family of observations can encode all state coordinates. Commutation
only needs to hold on the observed prefix. No shift across a nonzero initial
state is presumed. -/
theorem admissible_stable {F : I → Signal → Signal}
    (h : ∀ k x, Agree n (F k (lag 1 x)) (lag 1 (F k x))) :
    ShiftStable n (Admissible n F) := by
  rintro x ⟨hx,hf⟩
  have refl : Agree n (lag 1 x) (lag 1 x) := fun _ _ => rfl
  exact ⟨lag 1 x, ⟨delayed_integral hx refl,
    fun k => delayed_integral (hf k) (h k x)⟩, refl⟩

/-- A commuting scalar signal map sends a literally delay-closed source
to a delay-stable image, even if the image is not discrete. -/
theorem image_stable {F : Signal → Signal}
    (hl : ∀ x, L x → L (lag 1 x)) (h : ∀ x, Agree n (F (lag 1 x)) (lag 1 (F x))) :
    ShiftStable n (fun y => ∃ x, L x ∧ y = F x) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨lag 1 x,hl x hx,rfl⟩,h x⟩

end Pivots

end LatticeFiltration.FilterEquations
