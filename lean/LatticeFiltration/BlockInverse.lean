import Std

/-! DSP V. Two independent models. For polynomial constraints, splicing
at a plateau gives short polynomial witnesses. For a compatible tower,
a stable first projection gives coherent lifts, and a basis witness gives
unique convolution coordinates. All blocks have integral coordinates. -/
namespace LatticeFiltration.BlockInverse

abbrev Block (m : Nat) := Fin m → Int
abbrev Stream (m : Nat) := Nat → Block m
variable {m r : Nat}

def sub (x y : Block m) : Block m := fun i => x i - y i
def zero : Block m := fun _ => 0

/-- A transition consumes an input, existentially hiding any integral
output. Its states represent polynomial tails. -/
structure Relation (m r : Nat) where
  step : Block r → Block m → Block r → Prop
  idle : step zero zero zero
  diff : ∀ {a x b c y d}, step a x b → step c y d → step (sub a c) (sub x y) (sub b d)

namespace Relation
variable (R : Relation m r)

def path (a : Block r) : List (Block m) → Block r → Prop
  | [], b => a = b
  | x :: xs, b => ∃ c, R.step a x c ∧ path c xs b

def reached (n : Nat) (b : Block r) : Prop :=
  ∃ xs, xs.length = n ∧ R.path zero xs b

theorem cancel {xs ys : List (Block m)} {a b c d : Block r}
    (hx : R.path a xs b) (hy : R.path c ys d) (he : xs.length = ys.length) :
    ∃ zs, zs.length = xs.length ∧ R.path (sub a c) zs (sub b d) := by
  induction xs generalizing a c ys with
  | nil =>
    cases ys with
    | nil =>
      change a = b at hx
      change c = d at hy
      exact ⟨[], rfl, by rw [hx, hy]; rfl⟩
    | cons => simp at he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      obtain ⟨p,hp,hx⟩ := hx
      obtain ⟨q,hq,hy⟩ := hy
      obtain ⟨zs,hlen,hz⟩ := ih hx hy (by simpa using he)
      exact ⟨sub x y :: zs, by simp [hlen], _, R.diff hp hq, hz⟩

/-- An M+1 step solution and a return history of length M with the
same residual give a solution ending at zero with unchanged input head.
Padding it by idle steps now works at every horizon. -/
theorem splice {M : Nat} (plateau : ∀ b, R.reached (M+1) b → R.reached M b)
    {x : Block m} {xs : List (Block m)} {b : Block r}
    (len : xs.length = M) (h : R.path zero (x :: xs) b) :
    ∃ zs, zs.length = M ∧ R.path zero (x :: zs) zero := by
  obtain ⟨ys,hy,p⟩ := plateau b ⟨x :: xs, by simp [len], h⟩
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨zs,hz,hp⟩ := R.cancel pa p (len.trans hy.symm)
  have e : sub b b = zero := by funext i; simp [sub, zero]
  have f : sub a zero = a := by funext i; simp [sub, zero]
  rw [e, f] at hp
  exact ⟨zs,hz.trans len,a,ha,hp⟩

theorem reached_next (n : Nat) (b : Block r) :
    R.reached (n+1) b ↔ ∃ a x, R.reached n a ∧ R.step a x b := by
  have snoc (x : Block m) (ys : List (Block m)) (a : Block r) :
      R.path a (ys ++ [x]) b ↔ ∃ c, R.path a ys c ∧ R.step c x b := by
    induction ys generalizing a with
    | nil => simp [path]
    | cons y ys ih =>
      simp only [List.cons_append, path, ih]
      grind
  constructor
  · rintro ⟨xs,hx,h⟩
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys,x,rfl⟩
    · simp at hx
    · rw [List.concat_eq_append] at hx h
      obtain ⟨a,ha,hb⟩ := (snoc x ys zero).mp h
      exact ⟨a,x,⟨ys,by simpa using hx,ha⟩,hb⟩
  · rintro ⟨a,x,⟨ys,hy,ha⟩,hb⟩
    exact ⟨ys ++ [x], by simp [hy], (snoc x ys zero).mpr ⟨a,ha,hb⟩⟩

theorem fixed {M : Nat} (eq : R.reached (M+1) = R.reached M) (k : Nat) :
    R.reached (M+k) = R.reached M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    conv => rhs; rw [← eq]
    funext b
    exact propext (by rw [reached_next, ih, reached_next])

end Relation

def shift (x : Stream m) : Stream m
  | 0 => zero
  | n+1 => x n

def tail (x : Stream m) : Stream m := fun n => x (n+1)
def minus (x y : Stream m) : Stream m := fun n => sub (x n) (y n)

theorem split {x y : Stream m} (e : x 0 = y 0) :
    minus x y = shift (tail (minus x y)) := by
  funext n
  cases n with
  | zero => funext i; simp [minus, sub, shift, zero, e]
  | succ => rfl

structure Tower (K : Nat → Stream m → Prop) : Prop where
  empty : ∀ x, K 0 x
  short : ∀ n x, K (n+1) x → K n x
  leading : ∀ n x, K (n+1) (shift x) ↔ K n x
  translate : ∀ n x y, K n y → (K n (minus x y) ↔ K n x)
  localize : ∀ n x y, K n x → (∀ j, j < n → x j = y j) → K n y

variable {K L : Nat → Stream m → Prop} {M : Nat}

theorem Tower.truncate (h : Tower K) {a n : Nat} (ha : a ≤ n)
    (x : Stream m) (hx : K n x) : K a x := by
  induction n with
  | zero => rw [show a = 0 by omega]; exact h.empty x
  | succ n ih =>
    by_cases he : a = n+1
    · exact he.symm ▸ hx
    · exact ih (by omega) (h.short _ _ hx)

/-- Stabilization only concerns the first block. -/
def Stable (K : Nat → Stream m → Prop) (M : Nat) : Prop :=
  ∀ x, K (M+1) x → ∀ n, ∃ y, K n y ∧ x 0 = y 0

/-- An M tick lookahead suffices to decide extendibility of each prefix. -/
theorem Tower.extend (h : Tower K) (s : Stable K M) (k : Nat) (x : Stream m)
    (hx : K (M+k) x) :
    ∃ y, K (M+k+1) y ∧ ∀ j, j < k → x j = y j := by
  induction k generalizing x with
  | zero =>
    have hz (n : Nat) : K n (fun _ => zero) := by
      induction n with
      | zero => exact h.empty _
      | succ n ih =>
        have e : (fun _ => zero : Stream m) = shift (fun _ => zero) := by
          funext i; cases i <;> rfl
        rw [e, h.leading]; exact ih
    exact ⟨_, hz _, by intro j hj; omega⟩
  | succ k ih =>
    rw [Nat.add_succ] at hx ⊢
    obtain ⟨y,hy,e⟩ := s x (h.truncate (by omega) x hx) (M+k+1+1)
    have hd := (h.translate _ x y (h.short _ _ hy)).mpr hx
    rw [split e, h.leading] at hd
    obtain ⟨v,hv,hv'⟩ := ih _ hd
    let w : Stream m := fun i j => shift v i j + y i j
    have eq : minus w y = shift v := by funext i j; simp [w, minus, sub]
    refine ⟨w, (h.translate _ w y hy).mp (by rw [eq, h.leading]; exact hv), ?_⟩
    intro j hj
    cases j with
    | zero => funext i; simp [w, shift, zero, e]
    | succ j =>
      funext i
      have c := congrFun (hv' j (by omega)) i
      simp only [tail, minus, sub] at c
      simp [w, shift, ← c]

theorem Tower.lift (h : Tower K) (s : Stable K M) (x : Stream m) (hx : K (M+1) x) :
    ∃ y, (∀ n, K n y) ∧ x 0 = y 0 := by
  let V := fun i => {z : Stream m // K (M+(i+1)) z}
  let next : (i : Nat) → V i → V (i+1) := fun i z =>
    ⟨_, (h.extend s (i+1) z.val z.property).choose_spec.1⟩
  let seq : (i : Nat) → V i := Nat.rec (motive := V) ⟨x,hx⟩ next
  let y : Stream m := fun i => (seq i).val i
  have same (j n : Nat) (hj : j ≤ n) : (seq n).val j = y j := by
    induction n with
    | zero => have : j = 0 := by omega
              subst j; rfl
    | succ n ih =>
      by_cases he : j = n+1
      · subst j; rfl
      · exact ((h.extend s (n+1) _ (seq n).property).choose_spec.2 j
          (by omega)).symm.trans (ih (by omega))
  exact ⟨y, fun n => h.localize n _ y (h.truncate (by omega : n ≤ M+(n+1)) _
    (seq n).property) (fun j hj => same j n (by omega)), rfl⟩

/-- P acts on a constant block by a stream of blocks. The matrix
interpretation additionally requires linearity of this action. -/
abbrev Action (m : Nat) := Block m → Stream m

structure Witness (K : Nat → Stream m → Prop) (P : Action m) (M : Nat)
    : Prop extends Tower K where
  accepted : ∀ n c, K n (P c)
  basis : ∀ x, K (M+1) x → ∃ c, x 0 = P c 0
  faithful : ∀ c d, P c 0 = P d 0 → c = d

variable {P : Action m}

def peel (P : Action m) (x : Stream m) (c : Block m) :=
  tail (minus x (P c))

theorem Witness.step (w : Witness K P M) {x : Stream m} {c : Block m}
    (e : x 0 = P c 0) (n : Nat) :
    K (n+1) x ↔ K n (peel P x c) := by
  rw [← w.translate _ x _ (w.accepted _ c), split e, w.leading]; rfl

theorem Witness.recur (w : Witness K P M) (x : Stream m) {n : Nat} (hn : M ≤ n) :
    K (n+1) x ↔ ∃ c, x 0 = P c 0 ∧ K n (peel P x c) := by
  constructor
  · intro hx
    obtain ⟨c,e⟩ := w.basis x (w.truncate (by omega) x hx)
    exact ⟨c,e,(w.step e n).mp hx⟩
  · rintro ⟨c,e,hx⟩
    exact (w.step e n).mpr hx

theorem determine (w : Witness K P M) (v : Witness L P M)
    (base : ∀ x, K M x ↔ L M x) (n : Nat) (x : Stream m) : K n x ↔ L n x := by
  have above (k : Nat) (y : Stream m) : K (M+k) y ↔ L (M+k) y := by
    induction k generalizing y with
    | zero => exact base y
    | succ k ih =>
      rw [Nat.add_succ, w.recur _ (by omega), v.recur _ (by omega)]
      simp only [ih]
  have below (k a : Nat) (ha : a+k = M) (y : Stream m) : K a y ↔ L a y := by
    induction k generalizing a y with
    | zero => simp at ha; subst a; exact base y
    | succ k ih =>
      rw [← w.leading, ← v.leading]
      exact ih (a+1) (by omega) _
  by_cases hn : n ≤ M
  · exact below (M-n) n (by omega) x
  · have eq := above (n-M) x
    rwa [show M + (n-M) = n by omega] at eq

def conv (P : Action m) (c : Stream m) : Stream m
  | 0 => P (c 0) 0
  | i+1 => fun j => P (c 0) (i+1) j + conv P (tail c) i j

theorem peel_conv (c : Stream m) : peel P (conv P c) (c 0) = conv P (tail c) := by
  funext i j
  simp only [peel, tail, minus, sub, conv]; omega

theorem Witness.unique (w : Witness K P M) {c d : Stream m}
    (eq : conv P c = conv P d) : c = d := by
  funext n
  induction n generalizing c d with
  | zero => exact w.faithful _ _ (congrFun eq 0)
  | succ n ih =>
    have e := w.faithful (c 0) (d 0) (congrFun eq 0)
    exact ih (c := tail c) (d := tail d) (by rw [← peel_conv, eq, e, peel_conv])

theorem Witness.range (w : Witness K P M) (x : Stream m) :
    (∀ n, K n x) ↔ ∃ c, x = conv P c := by
  constructor
  · intro hx
    let V := {z : Stream m // ∀ n, K n z}
    let a : V → Block m := fun z => (w.basis z.val (z.property _)).choose
    have e (z : V) : z.val 0 = P (a z) 0 := (w.basis z.val (z.property _)).choose_spec
    let next : V → V := fun z =>
      ⟨peel P z.val (a z), fun n => (w.step (e z) n).mp (z.property _)⟩
    let seq : Nat → V := Nat.rec (motive := fun _ => V) ⟨x,hx⟩ (fun _ z => next z)
    let coeff (k : Nat) := fun j => a (seq (k+j))
    have rep (n k : Nat) : (seq k).val n = conv P (coeff k) n := by
      induction n generalizing k with
      | zero => exact e (seq k)
      | succ n ih =>
        have t : tail (coeff k) = coeff (k+1) := by
          funext i; simp only [tail, coeff]; rw [show k+(i+1) = k+1+i by omega]
        rw [conv, t, ← ih (k+1)]
        change (seq k).val (n+1) = fun j =>
          P (a (seq k)) (n+1) j + peel P (seq k).val (a (seq k)) n j
        funext j
        simp only [peel, tail, minus, sub]; omega
    exact ⟨coeff 0, funext (fun n => rep n 0)⟩
  · rintro ⟨c,rfl⟩ n
    induction n generalizing c with
    | zero => exact w.empty _
    | succ n ih =>
      rw [w.step (x := conv P c) (c := c 0) rfl, peel_conv]
      exact ih _

/-- An iterated transition with bounded integral height, strictly growing
until equality. For an FIR queue over Z/p^a, use log_p of the reachable
subgroup order, bounded by a times the number of scalar queue slots. -/
theorem queue_bound {S : Type} (step : S → S) (groups : Nat → S)
    (update : ∀ i, groups (i+1) = step (groups i))
    (height : S → Nat) (bound : Nat) (cap : ∀ i, height (groups i) ≤ bound)
    (gain : ∀ i, groups (i+1) ≠ groups i → height (groups i) < height (groups (i+1))) :
    groups (bound+1) = groups bound := by
  have grow (i : Nat) (ne : groups (i+1) ≠ groups i) : i+1 ≤ height (groups (i+1)) := by
    induction i with
    | zero => have := gain 0 ne; omega
    | succ i ih =>
      have prev : groups (i+1) ≠ groups i := by
        intro h
        exact ne ((update (i+1)).trans ((congrArg step h).trans (update i).symm))
      exact Nat.le_trans (Nat.succ_le_succ (ih prev)) (gain (i+1) ne)
  apply Classical.byContradiction
  intro ne
  have strict := grow bound ne
  have := cap (bound+1)
  omega

end LatticeFiltration.BlockInverse
