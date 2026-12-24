import Std.Tactic
import Init.Data.Rat.Lemmas

/-!
DSP III. Finite terminal characters and a uniform bank of rational streams.
Time is chronological, so the first coordinate in a row is the oldest tap
in use. Characters have rational representatives. We test equality modulo
the integers using their values on all integer words.
-/
namespace LatticeFiltration.StreamEquations

abbrev Word (n : Nat) := Fin n → Int
abbrev Row (n : Nat) := Fin n → Rat
abbrev Bank (k n : Nat) := Fin k → Row n

variable {n k : Nat} {A : Type}

def push (a : A) (v : Fin n → A) : Fin (n+1) → A := Fin.cases a v

def drop (v : Fin (n+1) → A) (i : Fin n) : A := v i.succ

@[simp] theorem push_first (a : A) (v : Fin n → A) : push a v 0 = a := rfl
@[simp] theorem drop_push (a : A) (v : Fin n → A) : drop (push a v) = v := rfl

theorem push_drop (v : Fin (n+1) → A) : push (v 0) (drop v) = v := by
  funext i
  cases i using Fin.cases <;> rfl

def trim (x : Word (n+1)) (i : Fin n) := x i.castSucc

theorem trim_push (a : Int) (x : Word (n+1)) :
    trim (push a x) = push a (trim x) := by
  funext i
  cases i using Fin.cases <;> rfl

def pad : {n : Nat} → Row n → Row (n+1)
  | 0, _ => fun _ => 0
  | _+1, w => push (w 0) (pad (drop w))

def delay : {n : Nat} → Word n → Word n
  | 0, x => x
  | _+1, x => push 0 (trim x)

def adj : {n : Nat} → Row n → Row n
  | 0, w => w
  | _+1, w => pad (drop w)

def pair : {n : Nat} → Row n → Word n → Rat
  | 0, _, _ => 0
  | _+1, w, x => w 0 * (x 0 : Rat) + pair (drop w) (drop x)

def Whole (a : Rat) : Prop := ∃ z : Int, a = z

def Ann (K : Word n → Prop) (w : Row n) : Prop := ∀ x, K x → Whole (pair w x)

def Same (w v : Row n) : Prop := ∀ x, Whole (pair w x - pair v x)

theorem Whole.add {a b : Rat} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u+v, (Rat.intCast_add ..).symm⟩

theorem Whole.sub {a b : Rat} (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u-v, (Rat.intCast_sub ..).symm⟩

theorem Whole.scale {a : Rat} (ha : Whole a) (z : Int) : Whole (a * z) := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨u*z, (Rat.intCast_mul ..).symm⟩

theorem Same.test {w v : Row n} (h : Same w v) (x : Word n) :
    Whole (pair w x) ↔ Whole (pair v x) := by
  constructor
  · intro hx
    have := hx.sub (h x)
    rwa [show pair w x - (pair w x - pair v x) = pair v x by grind] at this
  · intro hx
    simpa only [Rat.sub_add_cancel] using (h x).add hx

theorem pair_zero (w : Row n) : pair w (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pair, Rat.intCast_zero, Rat.mul_zero, Rat.zero_add]
    exact ih _

theorem zero_pair (x : Word n) : pair (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pair, Rat.zero_mul, Rat.zero_add]
    exact ih _

theorem pair_push_zero (w : Row (n+1)) (x : Word n) :
    pair w (push 0 x) = pair (drop w) x := by
  simp [pair, Rat.mul_zero, Rat.zero_add]

theorem pair_pad (w : Row n) (x : Word (n+1)) :
    pair (pad w) x = pair w (trim x) := by
  induction n with
  | zero => simp [pair, pad, Rat.zero_mul, Rat.zero_add]
  | succ n ih =>
    rw [pad, pair, drop_push, push_first, ih, pair]
    rfl

theorem adjoint (w : Row n) (x : Word n) :
    pair (adj w) x = pair w (delay x) := by
  cases n with
  | zero => rfl
  | succ n => rw [adj, delay, pair_pad, pair_push_zero]

theorem Ann.adj_closed {K : Word n → Prop} (hd : ∀ x, K x → K (delay x))
    {w : Row n} (hw : Ann K w) : Ann K (adj w) := by
  intro x hx
  rw [adjoint]
  exact hw _ (hd x hx)

private theorem delay_push (x : Word n) : delay (push 0 x) = push 0 (delay x) := by
  cases n with
  | zero =>
    rw [delay]
    exact congrArg (push (n := 0) (0 : Int)) (by funext i; exact Fin.elim0 i)
  | succ n => rw [delay, trim_push, delay]

theorem delay_iterate (x : Word n) (j : Nat) :
    Nat.repeat delay j (push 0 x) = push 0 (Nat.repeat delay j x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg delay ih).trans (delay_push _)

private theorem repeat_step (x : Word n) (i : Nat) :
    Nat.repeat delay (i+1) x = Nat.repeat delay i (delay x) := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg delay h

theorem nilpotent (x : Word n) : Nat.repeat delay n x = fun _ => 0 := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [repeat_step, delay, delay_iterate, ih]
    funext j
    cases j using Fin.cases <;> rfl

/-! A triangular chart describes K(n+1) by a first pivot and a copy
of K(n) on the tail. Prefix closure is deliberately separate. -/

variable {K : ∀ n : Nat, Word n → Prop}

structure Tower (K : ∀ n : Nat, Word n → Prop) where
  base : ∀ x, K 0 x
  d : Nat → Int
  pos : ∀ n, 0 < d n
  a : ∀ n, Word n
  step : ∀ n (x : Word (n+1)), K (n+1) x ↔
    ∃ z : Int, x 0 = d n * z ∧ K n (fun i => drop x i - z * a n i)

theorem Tower.leading (T : Tower K) (x : Word n) :
    K (n+1) (push 0 x) ↔ K n x := by
  rw [T.step]
  have h := T.pos n
  constructor
  · rintro ⟨z,hz,hx⟩
    rw [push_first] at hz
    have : z = 0 := (Int.mul_eq_zero.mp hz.symm).resolve_left (by omega)
    simpa [this] using hx
  · exact fun hx => ⟨0, by simp, by simpa⟩

theorem Tower.zero (T : Tower K) (n : Nat) : K n (fun _ => 0) := by
  induction n with
  | zero => exact T.base _
  | succ n ih =>
    exact (T.step _ _).mpr ⟨0, by simp, by simpa [drop]⟩

theorem Tower.column (T : Tower K) (n : Nat) : K (n+1) (push (T.d n) (T.a n)) := by
  exact (T.step _ _).mpr ⟨1, by simp, by simpa using T.zero n⟩

private theorem pair_sub (w : Row n) (x a : Word n) (z : Int) :
    pair w (fun i => x i - z * a i) = pair w x - pair w a * z := by
  induction n with
  | zero => simp only [pair]; grind
  | succ n ih =>
    simp only [pair, Rat.intCast_sub, Rat.intCast_mul]
    rw [show drop (fun i => x i - z * a i) =
      fun i => drop x i - z * drop a i from rfl, ih]
    grind

theorem Tower.restrict (T : Tower K) {w : Row (n+1)} (hw : Ann (K (n+1)) w) :
    Ann (K n) (drop w) := by
  intro x hx
  rw [← pair_push_zero]
  exact hw _ ((T.leading x).mpr hx)

theorem Tower.extend (T : Tower K) {v : Row n} (hv : Ann (K n) v)
    (r : Rat) (hr : Whole (r * T.d n + pair v (T.a n))) :
    Ann (K (n+1)) (push r v) := by
  intro x hx
  obtain ⟨z,hz,hy⟩ := (T.step n x).mp hx
  have he := (hr.scale z).add (hv _ hy)
  rw [pair_sub] at he
  rw [pair, push_first, drop_push, hz, Rat.intCast_mul]
  obtain ⟨u,hu⟩ := he
  exact ⟨u, by grind⟩

/-- Annihilators map onto the preceding level by deleting the first
coefficient. The extension cancels the reading on the first column. -/
theorem Tower.surjective (T : Tower K) {v : Row n} (hv : Ann (K n) v) :
    ∃ w, Ann (K (n+1)) w ∧ drop w = v := by
  have hd : (T.d n : Rat) ≠ 0 := by
    have := T.pos n
    simpa using (show T.d n ≠ 0 by omega)
  refine ⟨_, T.extend hv (-pair v (T.a n) / T.d n) ?_, rfl⟩
  exact ⟨0, by rw [Rat.div_mul_cancel hd]; grind⟩

theorem Tower.adj_image (T : Tower K) (r : Row (n+1)) :
    (∃ w, Ann (K (n+1)) w ∧ adj w = r) ↔ (∃ v, Ann (K n) v ∧ pad v = r) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, T.restrict hw, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := T.surjective hv
    exact ⟨w, hw, by rw [adj, he]⟩

/-- Concrete double annihilator, for arbitrary integer inputs.
Testing the head with 1/d forces an integer multiplier. -/
theorem Tower.separate (T : Tower K) (x : Word n) :
    K n x ↔ ∀ w, Ann (K n) w → Whole (pair w x) := by
  refine ⟨fun hx w hw => hw _ hx, ?_⟩
  induction n with
  | zero => exact fun _ => T.base _
  | succ n ih =>
    intro h
    have hd : (T.d n : Rat) ≠ 0 := by
      have := T.pos n
      simpa using (show T.d n ≠ 0 by omega)
    have hz : Ann (K n) (fun _ => 0) := fun y _ => ⟨0, by simp [zero_pair]⟩
    obtain ⟨z, he⟩ := h _ (T.extend hz (1 / (T.d n : Rat))
      ⟨1, by rw [Rat.div_mul_cancel hd, zero_pair]; simp [Rat.add_zero]⟩)
    rw [pair, push_first, drop_push, zero_pair] at he
    have hh := Rat.div_mul_cancel (a := 1) hd
    have hx : x 0 = T.d n * z := by
      rw [← Rat.intCast_inj, Rat.intCast_mul]
      grind
    refine (T.step n x).mpr ⟨z, hx, ih _ ?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := T.surjective hv
    have ht := (h w hw).sub ((hw _ (T.column n)).scale z)
    rw [pair, pair, push_first, drop_push, hx, Rat.intCast_mul] at ht
    rw [pair_sub]
    obtain ⟨u,hu⟩ := ht
    exact ⟨u, by grind⟩

/-! Lift actual terminal tests modulo the adjoint, then read all
their translates by applying the primal delay to the input. -/

def Pass (b : Bank k n) (x : Word n) : Prop :=
  ∀ j, j < n → ∀ i, Whole (pair (b i) (Nat.repeat delay j x))

def Fits (K : Word n → Prop) (b : Bank k n) : Prop :=
  ∀ x, K x ↔ Pass b x

def prev (b : Bank k (n+1)) : Bank k n := fun i => drop (b i)

theorem Pass.terminal {b : Bank k n} {x : Word n} (hx : Pass b x) (i : Fin k) :
    Whole (pair (b i) x) := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact hx 0 (Nat.zero_lt_succ n) i

theorem pass_leading (b : Bank k (n+1)) (x : Word n) :
    Pass b (push 0 x) ↔ Pass (prev b) x := by
  constructor
  · intro h j hj i
    have := h j (by omega) i
    rwa [delay_iterate, pair_push_zero] at this
  · intro h j hj i
    rw [delay_iterate, pair_push_zero]
    by_cases he : j = n
    · rw [he, nilpotent, pair_zero]
      exact ⟨0,rfl⟩
    · exact h j (by omega) i

theorem Tower.previous (T : Tower K) {b : Bank k (n+1)} (hb : Fits (K (n+1)) b) :
    Fits (K n) (prev b) := by
  intro x
  rw [← pass_leading, ← T.leading, hb]

/-- Integer combinations of the channels, allowing any representative
of zero modulo one. -/
inductive Span (b : Bank k n) : Row n → Prop where
  | channel (i : Fin k) : Span b (b i)
  | integral (w : Row n) (h : ∀ x, Whole (pair w x)) : Span b w
  | sub {u v} : Span b u → Span b v → Span b (fun i => u i - v i)

theorem sub_pair (u v : Row n) (x : Word n) :
    pair (fun i => u i - v i) x = pair u x - pair v x := by
  induction n with
  | zero => simp only [pair]; grind
  | succ n ih =>
    simp only [pair]
    rw [show drop (fun i => u i - v i) = fun i => drop u i - drop v i from rfl, ih]
    grind

theorem Span.test {b : Bank k n} {w : Row n} (hw : Span b w)
    (x : Word n) (hx : ∀ i, Whole (pair (b i) x)) : Whole (pair w x) := by
  induction hw with
  | channel i => exact hx i
  | integral w h => exact h x
  | sub _ _ ih ih' => rw [sub_pair]; exact ih.sub ih'

/-- The preimage of the dual of W/JW in integer words. -/
def Polar (K : Word n → Prop) (x : Word n) : Prop :=
  ∀ v, Ann K v → Whole (pair (adj v) x)

theorem Tower.polar_iff (T : Tower K) (x : Word n) :
    Polar (K n) x ↔ K n (delay x) := by
  simp only [Polar, adjoint]
  exact (T.separate _).symm

/-- Exact channel criterion on the dual side. Every terminal character
must vanish on K, and together they must separate Polar/K. -/
theorem Tower.bank_iff (T : Tower K) (b : Bank k n)
    (hd : ∀ x, K n x → K n (delay x)) :
    Fits (K n) b ↔ (∀ i, Ann (K n) (b i)) ∧
      ∀ x, Polar (K n) x → (∀ i, Whole (pair (b i) x)) → K n x := by
  constructor
  · intro hb
    refine ⟨fun i x hx => ((hb x).mp hx).terminal i, ?_⟩
    intro x h hx
    apply (hb x).mpr
    intro j hj i
    cases j with
    | zero => exact hx i
    | succ j =>
      rw [repeat_step]
      exact ((hb _).mp ((T.polar_iff x).mp h)) j (by omega) i
  · rintro ⟨rows, test⟩ x
    constructor
    · intro hx j hj i
      clear hj
      apply rows i
      induction j with
      | zero => exact hx
      | succ j ih => exact hd _ ih
    · intro hx
      have descend (r j : Nat) (he : j+r=n) : K n (Nat.repeat delay j x) := by
        induction r generalizing j with
        | zero =>
          rw [show j = n by omega, nilpotent]
          exact T.zero n
        | succ r ih =>
          exact test _ ((T.polar_iff _).mpr (ih (j+1) (by omega))) (hx j (by omega))
      exact descend n 0 (by omega)

/-- Soundness of lifting generators of W/JW. No abstract cardinality
hypothesis is needed. The supplied decomposition is modulo integral rows. -/
theorem Tower.lift_generators (T : Tower K) (b : Bank k n)
    (hd : ∀ x, K n x → K n (delay x))
    (rows : ∀ i, Ann (K n) (b i))
    (top : ∀ w, Ann (K n) w → ∃ v, Ann (K n) v ∧ Span b (fun i => w i - adj v i)) :
    Fits (K n) b := by
  apply (T.bank_iff b hd).mpr
  refine ⟨rows, ?_⟩
  intro x hp hx
  apply (T.separate x).mpr
  intro w hw
  obtain ⟨v,hv,hs⟩ := top w hw
  have hg := hs.test x hx
  rw [sub_pair] at hg
  simpa only [Rat.sub_add_cancel] using hg.add (hp v hv)

theorem drop_adj (w : Row (n+1)) : drop (adj w) = adj (drop w) := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n => rw [adj, pad, drop_push, adj]

theorem Span.previous {b : Bank k (n+1)} {w : Row (n+1)} (hw : Span b w) :
    Span (prev b) (drop w) := by
  induction hw with
  | channel i => exact .channel i
  | integral w h =>
    exact .integral _ (fun x => by rw [← pair_push_zero]; exact h _)
  | sub _ _ ih ih' => exact .sub ih ih'

/-- Generation modulo the adjoint descends along the surjective
restriction maps. No compatibility of independently chosen lifts is assumed. -/
theorem Tower.generators_previous (T : Tower K) (b : Bank k (n+1))
    (top : ∀ w, Ann (K (n+1)) w →
      ∃ v, Ann (K (n+1)) v ∧ Span b (fun i => w i - adj v i)) :
    ∀ w, Ann (K n) w → ∃ v, Ann (K n) v ∧ Span (prev b) (fun i => w i - adj v i) := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := T.surjective hw
  obtain ⟨v,hv,hs⟩ := top u hu
  refine ⟨_, T.restrict hv, ?_⟩
  rw [← drop_adj]
  exact hs.previous

/-! The finite list is a set of representatives for each stage.
Take the residue of the reading on the first column modulo its pivot.
This choice is closed under dropping the first coordinate. -/

def Tower.reps (T : Tower K) : (n : Nat) → List (Row n)
  | 0 => [fun _ => 0]
  | n+1 => (T.reps n).flatMap fun r =>
    (List.range (T.d n).toNat).map fun (j : Nat) =>
      push (((j : Int) - pair r (T.a n)) / T.d n) r

theorem Tower.reps_drop (T : Tower K) {w : Row (n+1)} (hw : w ∈ T.reps (n+1)) :
    drop w ∈ T.reps n := by
  rw [Tower.reps, List.mem_flatMap] at hw
  obtain ⟨r, hr, hw⟩ := hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  exact hr

theorem Tower.reps_ann (T : Tower K) {w : Row n} (hw : w ∈ T.reps n) :
    Ann (K n) w := by
  induction n with
  | zero => exact fun _ _ => ⟨0,rfl⟩
  | succ n ih =>
    rw [Tower.reps, List.mem_flatMap] at hw
    obtain ⟨r, hr, hw⟩ := hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    have hd : (T.d n : Rat) ≠ 0 := by
      have := T.pos n
      simpa using (show T.d n ≠ 0 by omega)
    apply T.extend (ih hr)
    exact ⟨j, by rw [Rat.div_mul_cancel hd, Rat.sub_add_cancel]⟩

theorem Tower.represent (T : Tower K) {w : Row n} (hw : Ann (K n) w) :
    ∃ r ∈ T.reps n, Same w r := by
  induction n with
  | zero =>
    exact ⟨_, List.mem_cons_self .., fun x => ⟨0, by simp only [pair]; grind⟩⟩
  | succ n ih =>
    obtain ⟨r, hr, he⟩ := ih (T.restrict hw)
    have h := (hw _ (T.column n)).sub (he (T.a n))
    rw [pair, push_first, drop_push] at h
    obtain ⟨z, hz⟩ := h
    have hp := T.pos n
    have hd : (T.d n : Rat) ≠ 0 := by simpa using (show T.d n ≠ 0 by omega)
    let j := (z % T.d n).toNat
    have hj0 := Int.emod_nonneg z (show T.d n ≠ 0 by omega)
    have hj1 := Int.emod_lt_of_pos z hp
    have hje : z = (j : Int) + T.d n * (z / T.d n) := by
      have := Int.emod_add_mul_ediv z (T.d n)
      unfold j
      omega
    let s : Rat := ((j : Int) - pair r (T.a n)) / T.d n
    have hs : s * T.d n = (j : Int) - pair r (T.a n) := Rat.div_mul_cancel hd
    have intDiff : Whole (w 0 - s) := by
      refine ⟨z / T.d n, ?_⟩
      have hl := congrArg (fun z : Int => (z : Rat)) hje
      simp only [Rat.intCast_add, Rat.intCast_mul] at hl
      grind
    refine ⟨push s r, ?_, ?_⟩
    · rw [Tower.reps, List.mem_flatMap]
      refine ⟨r, hr, List.mem_map.mpr ⟨j, List.mem_range.mpr ?_, rfl⟩⟩
      unfold j
      omega
    · intro x
      obtain ⟨u,hu⟩ := (intDiff.scale (x 0)).add (he (drop x))
      exact ⟨u, by rw [pair, pair, push_first, drop_push]; grind⟩

/-- The list selects a unique rational row for each character.
At a fixed tail, two eligible pivot readings differ by a multiple of
d and both lie in the same interval of d consecutive integers. -/
theorem Tower.reps_unique (T : Tower K) {w v : Row n}
    (hw : w ∈ T.reps n) (hv : v ∈ T.reps n) (he : Same w v) : w = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have ht : drop w = drop v := by
      apply ih (T.reps_drop hw) (T.reps_drop hv)
      intro x
      have := he (push 0 x)
      rwa [pair_push_zero, pair_push_zero] at this
    obtain ⟨z,hz⟩ := he (push 1 (fun _ => 0))
    simp only [pair, push_first, drop_push, pair_zero, Rat.add_zero, Rat.intCast_one,
      Rat.mul_one] at hz
    rw [Tower.reps, List.mem_flatMap] at hw hv
    obtain ⟨r, _, hw⟩ := hw
    obtain ⟨s, _, hv⟩ := hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    rw [drop_push, drop_push] at ht
    subst s
    rw [push_first, push_first] at hz
    have hp := T.pos n
    have hd : (T.d n : Rat) ≠ 0 := by simpa using (show T.d n ≠ 0 by omega)
    have h1 := Rat.div_mul_cancel (a := (j : Int) - pair r (T.a n)) hd
    have h2 := Rat.div_mul_cancel (a := (k : Int) - pair r (T.a n)) hd
    have eq : (j : Int) - k = z * T.d n := by
      rw [← Rat.intCast_inj, Rat.intCast_sub, Rat.intCast_mul]
      grind
    rw [List.mem_range] at hj hk
    have small : j = k := by
      by_cases hz : 0 < z
      · have : 1 * T.d n ≤ z * T.d n := Int.mul_le_mul_of_nonneg_right hz (by omega)
        omega
      by_cases hz' : z < 0
      · have : z * T.d n ≤ -1 * T.d n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      rw [show z = 0 by omega, Int.zero_mul] at eq
      omega
    rw [small]

theorem Fits.stable {L : Word n → Prop} {b : Bank k n}
    (hb : Fits L b) (x : Word n) (hx : L x) : L (delay x) := by
  apply (hb _).mpr
  intro j hj i
  rw [← repeat_step]
  by_cases he : j+1 = n
  · rw [he, nilpotent, pair_zero]
    exact ⟨0,rfl⟩
  · exact (hb x).mp hx _ (by omega) i

/-- An explicit finite bank (generally redundant) gives the reverse
direction of the finite inverse theorem in a triangular tower. -/
theorem Tower.finite_iff (T : Tower K) (n : Nat) :
    (∃ k, ∃ b : Bank k n, Fits (K n) b) ↔ ∀ x, K n x → K n (delay x) := by
  constructor
  · rintro ⟨_,_,hb⟩
    exact hb.stable
  · intro hd
    refine ⟨(T.reps n).length, (T.reps n).get, ?_⟩
    apply (T.bank_iff _ hd).mpr
    refine ⟨fun i => T.reps_ann (List.get_mem ..), ?_⟩
    intro x _ hx
    apply (T.separate x).mpr
    intro w hw
    obtain ⟨r, hr, he⟩ := T.represent hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact (he.test _).mpr (hx i)

theorem Tower.stable_iff_prefix (T : Tower K) (n : Nat) :
    (∀ x, K (n+1) x → K (n+1) (delay x)) ↔ ∀ x, K (n+1) x → K n (trim x) := by
  simp only [delay, T.leading]

private def tuples (l : List A) : (k : Nat) → List (Fin k → A)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => l.flatMap fun a => (tuples l k).map (push a)

private theorem tuples_mem {l : List A} {b : Fin k → A} (h : ∀ i, b i ∈ l) :
    b ∈ tuples l k := by
  induction k with
  | zero =>
    suffices b = fun i => Fin.elim0 i by rw [this]; exact List.mem_cons_self ..
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    rw [tuples, List.mem_flatMap]
    exact ⟨_, h 0, List.mem_map.mpr ⟨drop b, ih (fun i => h i.succ), push_drop b⟩⟩

/-- Replace simultaneous tests by a member of the finite list,
without changing the arithmetic behavior of any input. -/
theorem Tower.normalize (T : Tower K) {b : Bank k n} (hb : Fits (K n) b) :
    ∃ c : Bank k n, (∀ i, c i ∈ T.reps n) ∧ Fits (K n) c := by
  have hh (i : Fin k) : Ann (K n) (b i) := fun x hx => ((hb x).mp hx).terminal i
  let c := fun i => Classical.choose (T.represent (hh i))
  have hc (i : Fin k) : c i ∈ T.reps n ∧ Same (b i) (c i) :=
    Classical.choose_spec (T.represent (hh i))
  refine ⟨c, fun i => (hc i).1, ?_⟩
  intro x
  rw [hb]
  constructor
  · intro hx j hj i
    exact ((hc i).2.test _).mp (hx j hj i)
  · intro hx j hj i
    exact ((hc i).2.test _).mpr (hx j hj i)

/-! Finite branching, with no assumption that a given bank at length
n can be extended even once. A live bank has descendants at every depth. -/

private theorem choose_persistent {P : Nat → A → Prop} (l : List A)
    (down : ∀ i j a, i ≤ j → P j a → P i a)
    (all : ∀ j, ∃ a ∈ l, P j a) : ∃ a ∈ l, ∀ j, P j a := by
  induction l with
  | nil => simpa using all 0
  | cons a l ih =>
    by_cases h : ∀ j, P j a
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨s,hs⟩ := Classical.not_forall.mp h
      have hh (j : Nat) : ∃ b ∈ l, P j b := by
        obtain ⟨b,hb,hp⟩ := all (j+s)
        rcases List.mem_cons.mp hb with rfl | hl
        · exact False.elim (hs (down s _ _ (by omega) hp))
        · exact ⟨b, hl, down j _ _ (by omega) hp⟩
      obtain ⟨b,hb,hp⟩ := ih hh
      exact ⟨b,List.mem_cons_of_mem _ hb,hp⟩

namespace Tower

variable (T : Tower K)

private def Good (b : Bank k n) : Prop := (∀ i, b i ∈ T.reps n) ∧ Fits (K n) b

private def Alive : Nat → {n : Nat} → Bank k n → Prop
  | 0, _, b => T.Good b
  | s+1, _, b => ∃ c, prev c = b ∧ Alive s c

private theorem good_prev {b : Bank k (n+1)} (hb : T.Good b) : T.Good (prev b) :=
  ⟨fun i => T.reps_drop (hb.1 i), T.previous hb.2⟩

private theorem alive_down (i j : Nat) (b : Bank k n) (h : i ≤ j)
    (hb : T.Alive j b) : T.Alive i b := by
  induction j generalizing i n with
  | zero =>
    rw [show i = 0 by omega]
    exact hb
  | succ j ih =>
    rw [Alive] at hb
    obtain ⟨c,rfl,hc⟩ := hb
    cases i with
    | zero =>
      rw [Alive]
      apply T.good_prev
      exact ih 0 c (by omega) hc
    | succ i =>
      rw [Alive]
      exact ⟨c,rfl,ih i c (by omega) hc⟩

private theorem live_child {b : Bank k n} (h : ∀ j, T.Alive j b) :
    ∃ c, prev c = b ∧ ∀ j, T.Alive j c := by
  have he (j : Nat) :
      ∃ c ∈ tuples (T.reps (n+1)) k, prev c = b ∧ T.Alive j c := by
    have hr := h (j+1)
    rw [Alive] at hr
    obtain ⟨c,hc,ha⟩ := hr
    have hg : T.Good c := T.alive_down 0 j c (by omega) ha
    exact ⟨c, tuples_mem hg.1, hc, ha⟩
  obtain ⟨c,_,hc⟩ := choose_persistent (P := fun j c => prev c = b ∧ T.Alive j c)
    _ (fun i j a hle h' => ⟨h'.1,T.alive_down i j a hle h'.2⟩) he
  exact ⟨c,(hc 0).1,fun j => (hc j).2⟩

end Tower

/-- A stream of taps in increasing lag becomes a reversed terminal row. -/
def terminalRow (h : Nat → Rat) : (n : Nat) → Row n
  | 0 => fun _ => 0
  | n+1 => push (h n) (terminalRow h n)

/-- Uniform synthesis for *unrestricted* rational impulse sequences.
Finiteness of k is essential to this compactness argument. No recurrence
or fixed register count is inferred. The reverse implication is immediate. -/
theorem Tower.uniform (T : Tower K) :
    (∀ n, ∃ b : Bank k n, Fits (K n) b) ↔
      ∃ h : Fin k → Nat → Rat, ∀ n, Fits (K n) (fun i => terminalRow (h i) n) := by
  constructor
  · intro each
    have grow (s n : Nat) : ∃ b : Bank k n, T.Alive s b := by
      induction s generalizing n with
      | zero =>
        obtain ⟨b,hb⟩ := each n
        exact T.normalize hb
      | succ s ih =>
        obtain ⟨c,hc⟩ := ih (n+1)
        exact ⟨prev c, by rw [Tower.Alive]; exact ⟨c,rfl,hc⟩⟩
    let Live := fun n => { b : Bank k n // ∀ j, T.Alive j b }
    let root : Bank k 0 := fun _ i => Fin.elim0 i
    have hr (j : Nat) : T.Alive j root := by
      obtain ⟨b,hb⟩ := grow j 0
      have he : b = root := by funext _ i; exact Fin.elim0 i
      rwa [he] at hb
    let next : (n : Nat) → Live n → Live (n+1) := fun _ b =>
      ⟨Classical.choose (T.live_child b.2), (Classical.choose_spec (T.live_child b.2)).2⟩
    let path : (n : Nat) → Live n := Nat.rec (motive := Live) ⟨root,hr⟩ next
    have coherent (n : Nat) : prev (path (n+1)).val = (path n).val :=
      (Classical.choose_spec (T.live_child (path n).property)).1
    let h : Fin k → Nat → Rat := fun i n => (path (n+1)).val i 0
    have eq (n : Nat) : (fun i => terminalRow (h i) n) = (path n).val := by
      induction n with
      | zero => funext _ i; exact Fin.elim0 i
      | succ n ih =>
        funext i
        rw [terminalRow, congrFun ih i, ← coherent n]
        exact push_drop _
    refine ⟨h, fun n => ?_⟩
    rw [eq]
    have hg : T.Good (path n).val := (path n).property 0
    exact hg.2
  · rintro ⟨h,hh⟩ n
    exact ⟨_, hh n⟩

end LatticeFiltration.StreamEquations
