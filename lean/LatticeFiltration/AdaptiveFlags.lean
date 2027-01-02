import LatticeFiltration.ExtremalPersistence
/-!
CCXXX §6. Adaptive changes on matrix representatives of complete flags.
A matrix is stored as its action and its contragredient action, characterized
by the standard pairing. The arguments work over any commutative ring.
-/

namespace LatticeFiltration.AdaptiveFlags
open Lean.Grind

variable {K : Type} [CommRing K] {n : Nat}

abbrev Vec (K : Type) (n : Nat) := Fin n → K

def axis (i : Fin n) : Vec K n := fun j => if j = i then 1 else 0
def axpy (x : Vec K n) (a : K) (y : Vec K n) : Vec K n := fun j => x j + a * y j
def diff (x y : Vec K n) : Vec K n := fun j => x j - y j

private def sumProd (x y : Vec K n) : List (Fin n) → K
  | [] => 0
  | i :: l => x i * y i + sumProd x y l

def dot (x y : Vec K n) : K := sumProd x y (List.finRange n)

theorem dot_symm (x y : Vec K n) : dot x y = dot y x := by
  unfold dot
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => rw [sumProd, sumProd, ih]; grind

theorem dot_axpy (x y z : Vec K n) (a : K) :
    dot (axpy x a y) z = dot x z + a * dot y z := by
  unfold dot
  induction List.finRange n with
  | nil => simp only [sumProd]; grind
  | cons i l ih => simp only [sumProd, ih, axpy]; grind

theorem dot_diff (x y z : Vec K n) : dot (diff x y) z = dot x z - dot y z := by
  unfold dot
  induction List.finRange n with
  | nil => simp only [sumProd]; grind
  | cons i l ih => simp only [sumProd, ih, diff]; grind

private theorem axis_eval (x : Vec K n) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    sumProd (axis i) x l = if i ∈ l then x i else 0 := by
  induction l with
  | nil => simp [sumProd]
  | cons j l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp hl
    rw [sumProd, ih tail]
    by_cases h : j = i
    · subst j
      simp only [List.mem_cons, axis, absent, ite_true, ite_false, true_or]
      grind
    simp only [List.mem_cons, axis, h, Ne.symm h, ite_false, false_or]
    grind

theorem axis_dot (i : Fin n) (x : Vec K n) : dot (axis i) x = x i := by
  rw [dot, axis_eval _ _ _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]

theorem dot_axis (x : Vec K n) (i : Fin n) : dot x (axis i) = x i := by
  rw [dot_symm, axis_dot]

theorem dot_ext (x y : Vec K n) (eq : ∀ z, dot x z = dot y z) : x = y := by
  funext i
  simpa only [dot_axis] using eq (axis i)

def Onto {A : Type} (f : A → A) := ∀ y, ∃ x, f x = y

/-- An invertible linear matrix with inverse transpose, via preservation
of the coordinate pairing. Linearity and injectivity follow below. -/
structure GL (K : Type) [CommRing K] (n : Nat) where
  act : Vec K n → Vec K n
  dual : Vec K n → Vec K n
  onto : Onto act
  dualOnto : Onto dual
  isPair : ∀ x y, dot (act x) (dual y) = dot x y

namespace GL
variable (X Y : GL K n)

def flip : GL K n where
  act := X.dual
  dual := X.act
  onto := X.dualOnto
  dualOnto := X.onto
  isPair x y := by rw [dot_symm, X.isPair, dot_symm]

theorem injective {x y : Vec K n} (h : X.act x = X.act y) : x = y := by
  apply dot_ext
  intro z
  rw [← X.isPair, ← X.isPair y, h]

theorem linear (x y : Vec K n) (a : K) :
    X.act (axpy x a y) = axpy (X.act x) a (X.act y) := by
  apply dot_ext
  intro z
  obtain ⟨t,rfl⟩ := X.dualOnto z
  rw [X.isPair, dot_axpy, dot_axpy, X.isPair, X.isPair]

theorem sub (x y : Vec K n) :
    X.act (diff x y) = diff (X.act x) (X.act y) := by
  apply dot_ext
  intro z
  obtain ⟨t,rfl⟩ := X.dualOnto z
  rw [X.isPair, dot_diff, dot_diff, X.isPair, X.isPair]

theorem ext (eq : ∀ x, X.act x = Y.act x) : X = Y := by
  have ed : X.dual = Y.dual := by
    funext y
    apply dot_ext
    intro z
    obtain ⟨x,rfl⟩ := X.onto z
    rw [dot_symm, X.isPair, dot_symm _ (X.act x), eq x, Y.isPair]
  have ea := funext eq
  cases X
  cases Y
  cases ea
  cases ed
  rfl

def mul : GL K n where
  act := X.act ∘ Y.act
  dual := X.dual ∘ Y.dual
  onto z := by
    obtain ⟨x,rfl⟩ := X.onto z
    obtain ⟨y,rfl⟩ := Y.onto x
    exact ⟨y,rfl⟩
  dualOnto z := by
    obtain ⟨x,rfl⟩ := X.dualOnto z
    obtain ⟨y,rfl⟩ := Y.dualOnto x
    exact ⟨y,rfl⟩
  isPair x y := (X.isPair _ _).trans (Y.isPair x y)
end GL

/-- Right multiplication by I + a d eᵢᵀ with dᵢ = 0. -/
def shift (i : Fin n) (d : Vec K n) (a : K) (x : Vec K n) :=
  axpy x (a * x i) d

/-- Inverse transpose of the same shear. -/
def shiftDual (i : Fin n) (d : Vec K n) (a : K) (y : Vec K n) :=
  axpy y (-a * dot y d) (axis i)

theorem shift_cancel (i : Fin n) (d : Vec K n) (zero : d i = 0) (a : K) (x : Vec K n) :
    shift i d a (shift i d (-a) x) = x := by
  funext j
  simp only [shift, axpy, zero]
  grind

theorem shiftDual_cancel (i : Fin n) (d : Vec K n) (zero : d i = 0) (a : K) (y : Vec K n) :
    shiftDual i d a (shiftDual i d (-a) y) = y := by
  unfold shiftDual
  rw [dot_axpy, axis_dot, zero]
  funext j
  unfold axpy
  grind

def shear (i : Fin n) (d : Vec K n) (zero : d i = 0) (a : K) : GL K n where
  act := shift i d a
  dual := shiftDual i d a
  onto x := ⟨_, shift_cancel i d zero a x⟩
  dualOnto y := ⟨_, shiftDual_cancel i d zero a y⟩
  isPair x y := by
    unfold shift shiftDual
    rw [dot_symm, dot_axpy, axis_dot, dot_symm y, dot_axpy, dot_symm d]
    change _ + _ * (x i + a * x i * d i) = _
    rw [zero]
    grind

/-- A permutation, with both directions provided. -/
structure Change (A : Type) where
  run : A → A
  undo : A → A
  left : ∀ x, undo (run x) = x
  right : ∀ y, run (undo y) = y

namespace Change
variable {A : Type}

def refl (A : Type) : Change A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def seq (s t : Change A) : Change A where
  run x := t.run (s.run x)
  undo y := s.undo (t.undo y)
  left x := by rw [t.left,s.left]
  right y := by rw [s.right,t.right]

theorem perm (s : Change A) (l : List A) (nd : l.Nodup) (all : ∀ x, x ∈ l) :
    (l.map s.run).Perm l := by
  have inj : Function.Injective s.run := by
    intro x y he
    rw [← s.left x, ← s.left y, he]
  have noRepeat : (l.map s.run).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) nd
  exact (List.perm_ext_iff_of_nodup noRepeat nd).mpr fun x =>
    ⟨fun _ => all x,fun _ => List.mem_map.mpr ⟨s.undo x,all _,s.right x⟩⟩
end Change

/-- A time-indexed family of exposed rows, growing with local time. -/
structure Rows (n : Nat) where
  exposed : Nat → Fin n → Prop
  mono : ∀ h k, h ≤ k → ∀ i, exposed h i → exposed k i
  start : ∀ i, ¬ exposed 0 i

def front (n : Nat) : Rows n :=
  ⟨fun h i => i.val < h, fun _ _ _ _ _ => by omega, fun _ _ => by omega⟩

def back (n : Nat) : Rows n :=
  ⟨fun h i => n - h ≤ i.val, fun _ _ _ _ _ => by omega, fun i h => by omega⟩

/-- Prefix or suffix kernel. -/
def Kills (R : Rows n) (X : GL K n) (h : Nat) (x : Vec K n) : Prop :=
  ∀ i, R.exposed h i → X.act x i = 0

def residual (X : GL K n) (h : Nat) := Kills (front n) X h

def annihilator (W : Vec K n → Prop) (y : Vec K n) : Prop :=
  ∀ x, W x → dot x y = 0

theorem suffix_iff (X : GL K n) (h : Nat) (hh : h ≤ n) (y : Vec K n) :
    Kills (back n) X.flip (n-h) y ↔ annihilator (residual X h) y := by
  constructor
  · intro killed x hx
    rw [← X.isPair, dot]
    unfold residual Kills front at hx
    unfold Kills back at killed
    induction List.finRange n with
    | nil => rfl
    | cons i l ih =>
      rw [sumProd,ih]
      by_cases hi : i.val < h
      · rw [hx i hi]; grind
      have hy : X.dual y i = 0 := killed i (by omega)
      rw [hy]; grind
  · intro ann i hi
    change n-(n-h) ≤ i.val at hi
    obtain ⟨x,hx⟩ := X.onto (axis i)
    have hW : residual X h x := by
      intro j hj
      change j.val < h at hj
      rw [hx, axis, ite_eq_right (show j ≠ i by omega)]
    change X.dual y i = 0
    rw [← axis_dot i (X.dual y), ← hx, X.isPair]
    exact ann x hW

/-- The nonempty normalized witness slices assigned to one pivot.
No common point of the whole family is assumed. The family need not be finite. -/
structure Slot (K : Type) [CommRing K] (n : Nat) where
  key : Fin n
  family : (Vec K n → Prop) → Prop
  nonempty : ∃ U, family U
  normalized : ∀ U, family U → ∀ u, U u → u key = 1
  overlap : ∀ U, family U → ∀ W, family W → ∃ z, U z ∧ W z

namespace Slot
variable (s : Slot K n) (R : Rows n) (X : GL K n)

def Contains (v : Vec K n) : Prop := ∃ U, s.family U ∧ U v

def Eligible (U : Vec K n → Prop) (h : Nat) : Prop :=
  ∀ x, U x → ∀ y, U y → Kills R X h (diff x y)

private theorem largest (P : Nat → Prop) (p : P 0) (m : Nat) :
    ∃ k, k ≤ m ∧ P k ∧ ∀ h, h ≤ m → P h → h ≤ k := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,p,fun _ le _ => le⟩
  | succ m ih =>
    by_cases q : P (m+1)
    · exact ⟨m+1,Nat.le_refl _,q,fun _ le _ => le⟩
    obtain ⟨k,le,hk,maximal⟩ := ih
    refine ⟨k,by omega,hk,?_⟩
    intro h hm ph
    apply maximal h _ ph
    have ne : h ≠ m+1 := fun e => q (e ▸ ph)
    omega

/-- Selection depends only on eligibility, not on the current column. -/
def Best (v : Vec K n) : Prop :=
  ∃ W, s.family W ∧ W v ∧ ∀ U, s.family U → ∀ h, h ≤ n →
    Eligible R X U h → Eligible R X W h

theorem exists_best : ∃ v, s.Best R X v := by
  let P (h : Nat) := ∃ W, s.family W ∧ Eligible R X W h
  have p : P 0 := by
    obtain ⟨W,hw⟩ := s.nonempty
    exact ⟨W,hw,fun _ _ _ _ i hi => (R.start i hi).elim⟩
  obtain ⟨k,_,⟨W,hw,ok⟩,maximal⟩ := largest P p n
  obtain ⟨v,hv,_⟩ := s.overlap W hw W hw
  refine ⟨v,W,hw,hv,?_⟩
  intro U hu h hn eligible x hx y hy i hi
  exact ok x hx y hy i (R.mono h k (maximal h hn ⟨U,hu,eligible⟩) i hi)

noncomputable def pick := Classical.choose (s.exists_best R X)

theorem pick_best : s.Best R X (s.pick R X) :=
  Classical.choose_spec (s.exists_best R X)

theorem pick_mem : s.Contains (s.pick R X) := by
  obtain ⟨W,hw,hv,_⟩ := s.pick_best R X
  exact ⟨W,hw,hv⟩

theorem pick_key : s.pick R X s.key = 1 := by
  obtain ⟨W,hw,hv⟩ := s.pick_mem R X
  exact s.normalized _ hw _ hv

theorem pick_hit (U : Vec K n → Prop) (hu : s.family U) (h : Nat) (hn : h ≤ n)
    (hit : ∀ u, U u → Kills R X h u) : Kills R X h (s.pick R X) := by
  have eligible : Eligible R X U h := by
    intro x hx y hy i hi
    rw [X.sub]
    change X.act x i - X.act y i = 0
    rw [hit x hx i hi, hit y hy i hi]
    grind
  obtain ⟨W,hw,hv,best⟩ := s.pick_best R X
  obtain ⟨z,hz,hz'⟩ := s.overlap U hu W hw
  intro i hi
  have e := best U hu h hn eligible _ hv z hz' i hi
  rw [X.sub] at e
  change X.act (s.pick R X) i - X.act z i = 0 at e
  rw [hit z hz i hi] at e
  grind

noncomputable def delta := diff (s.pick R X) (axis s.key)

theorem delta_key : s.delta R X s.key = 0 := by
  simp only [delta,diff,axis,s.pick_key,ite_true]
  grind

noncomputable def step (a : K) :=
  X.mul (shear s.key (s.delta R X) (s.delta_key R X) a)

theorem fixed (a : K) (z : Vec K n) (hz : z s.key = 0) :
    (s.step R X a).act z = X.act z := by
  change X.act (axpy z (a * z s.key) _) = _
  apply congrArg X.act
  funext j
  unfold axpy
  rw [hz]
  grind

theorem fixedDual (a : K) (z : Vec K n)
    (hz : ∀ v, s.Contains v → dot z (diff v (axis s.key)) = 0) :
    (s.step R X a).dual z = X.dual z := by
  change X.dual (axpy z (-a * dot z (s.delta R X)) _) = _
  apply congrArg X.dual
  funext j
  unfold axpy delta
  rw [hz _ (s.pick_mem R X)]
  grind

private theorem eligibility_unchanged (a : K) (U : Vec K n → Prop) (hu : s.family U) (h : Nat) :
    Eligible R (s.step R X a) U h ↔ Eligible R X U h := by
  have eq (x : Vec K n) (hx : U x) (y : Vec K n) (hy : U y) :
      Kills R (s.step R X a) h (diff x y) = Kills R X h (diff x y) := by
    have zero : diff x y s.key = 0 := by
      rw [diff, s.normalized _ hu x hx, s.normalized _ hu y hy]
      grind
    unfold Kills
    rw [s.fixed R X a _ zero]
  exact ⟨fun p x hx y hy => (eq x hx y hy).mp (p x hx y hy),
    fun p x hx y hy => (eq x hx y hy).mpr (p x hx y hy)⟩

/-- The decoder recovers exactly the same maximizer, including ties. -/
theorem pick_step (a : K) : s.pick R (s.step R X a) = s.pick R X := by
  have eq : s.Best R (s.step R X a) = s.Best R X := by
    funext v
    apply propext
    constructor
    · rintro ⟨W,hw,hv,maximal⟩
      exact ⟨W,hw,hv,fun U hu h hn eh =>
        (s.eligibility_unchanged R X a W hw h).mp
          (maximal U hu h hn ((s.eligibility_unchanged R X a U hu h).mpr eh))⟩
    · rintro ⟨W,hw,hv,maximal⟩
      exact ⟨W,hw,hv,fun U hu h hn eh =>
        (s.eligibility_unchanged R X a W hw h).mpr
          (maximal U hu h hn ((s.eligibility_unchanged R X a U hu h).mp eh))⟩
  unfold pick
  grind

theorem step_cancel (a : K) : s.step R (s.step R X (-a)) a = X := by
  apply GL.ext
  intro x
  change X.act (shift s.key (s.delta R X) (-a)
    (shift s.key (s.delta R (s.step R X (-a))) a x)) = _
  have eq : s.delta R (s.step R X (-a)) = s.delta R X := by rw [delta,s.pick_step]; rfl
  rw [eq]
  have c := shift_cancel s.key _ (s.delta_key R X) (-a) x
  rw [show - -a = a by grind] at c
  rw [c]

noncomputable def change : Change (GL K n) where
  run X := s.step R X 1
  undo X := s.step R X (-1)
  left X := by simpa only [show - -(1 : K) = 1 by grind] using s.step_cancel R X (-1)
  right X := s.step_cancel R X 1

theorem pivot : ((s.change R).run X).act (axis s.key) = X.act (s.pick R X) := by
  change X.act (shift s.key (s.delta R X) 1 (axis s.key)) = _
  apply congrArg X.act
  funext j
  simp only [shift, axpy, axis, delta, diff, ite_true]
  grind

end Slot

/-- Process the last column first. No later slice uses this coordinate. -/
def Triangular (L : List (Slot K n)) : Prop :=
  L.Pairwise fun s t => t.key ≠ s.key ∧ ∀ v, t.Contains v → v s.key = 0

def Protected (L : List (Slot K n)) (z : Vec K n) : Prop :=
  ∀ s ∈ L, ∀ v, s.Contains v → dot z (diff v (axis s.key)) = 0

noncomputable def sweep (R : Rows n) : List (Slot K n) → Change (GL K n)
  | [] => .refl _
  | s :: L => (s.change R).seq (sweep R L)

variable (R : Rows n) (L : List (Slot K n)) (X : GL K n)

theorem sweep_fixed (z : Vec K n) (hz : ∀ s ∈ L, z s.key = 0) :
    ((sweep R L).run X).act z = X.act z := by
  induction L generalizing X with
  | nil => rfl
  | cons s L ih =>
    rw [sweep]
    change ((sweep R L).run ((s.change R).run X)).act z = _
    rw [ih _ (fun t ht => hz t (List.mem_cons_of_mem _ ht))]
    exact s.fixed R X 1 z (hz s List.mem_cons_self)

theorem sweep_fixedDual (z : Vec K n) (hz : Protected L z) :
    ((sweep R L).run X).dual z = X.dual z := by
  induction L generalizing X with
  | nil => rfl
  | cons s L ih =>
    rw [sweep]
    change ((sweep R L).run ((s.change R).run X)).dual z = _
    rw [ih _ (fun t ht => hz t (List.mem_cons_of_mem _ ht))]
    exact s.fixedDual R X 1 z (hz s List.mem_cons_self)

theorem sweep_hit (order : Triangular L) (s : Slot K n) (hs : s ∈ L)
    (U : Vec K n → Prop) (hu : s.family U) (h : Nat) (hn : h ≤ n)
    (hit : ∀ x, U x → Kills R X h x) :
    Kills R ((sweep R L).run X) h (axis s.key) := by
  induction L generalizing X with
  | nil => cases hs
  | cons t L ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    rw [sweep]
    change Kills R ((sweep R L).run ((t.change R).run X)) _ _
    rcases List.mem_cons.mp hs with eq | later
    · subst t
      have fix : ∀ t ∈ L, (axis s.key : Vec K n) t.key = 0 :=
        fun t ht => ite_eq_right (first t ht).1
      unfold Kills
      rw [sweep_fixed R L _ _ fix, s.pivot R X]
      exact s.pick_hit R X U hu h hn hit
    · apply ih _ tail later
      intro x hx i hi
      have eq := t.fixed R X 1 x ((first s later).2 x ⟨U,hu,hx⟩)
      change (t.step R X 1).act x i = 0
      rw [eq]
      exact hit x hx i hi

/-- Primal changes preserve normalized dual witnesses. Dual changes
preserve primal pivot axes. Only these two orthogonality tests are used. -/
structure Compatible (P D : List (Slot K n)) : Prop where
  primal : Triangular P
  dual : Triangular D
  keepDual : ∀ s ∈ D, ∀ z, s.Contains z → Protected P z
  keepPrimal : ∀ s ∈ P, Protected D (axis s.key)

def swap (K : Type) [CommRing K] (n : Nat) : Change (GL K n) :=
  ⟨GL.flip,GL.flip,fun _ => rfl,fun _ => rfl⟩

noncomputable def couple (P D : List (Slot K n)) : Change (GL K n) :=
  (sweep (front n) P).seq ((swap K n).seq ((sweep (back n) D).seq (swap K n)))

variable {P D : List (Slot K n)}

/-- Both implications hold simultaneously for every time on the same
input matrix. The two sides use the residual space and its annihilator. -/
theorem simultaneous (ok : Compatible P D) (A : GL K n) :
    let B := (couple P D).run A
    ∀ h, h ≤ n →
      (∀ s ∈ P, ∀ U, s.family U → (∀ x, U x → residual A h x) →
        residual B h (axis s.key)) ∧
      (∀ s ∈ D, ∀ U, s.family U → (∀ y, U y → annihilator (residual A h) y) →
        annihilator (residual B h) (axis s.key)) := by
  let Y := (sweep (front n) P).run A
  let Z := (sweep (back n) D).run Y.flip
  change ∀ h, h ≤ n → _ ∧ _
  intro h hn
  constructor
  · intro s hs U hu hit
    change ∀ i, _ → Z.dual (axis s.key) i = 0
    intro i hi
    have eq : Z.dual (axis s.key) = Y.act (axis s.key) :=
      sweep_fixedDual _ _ _ _ (ok.keepPrimal s hs)
    rw [eq]
    exact sweep_hit _ _ _ ok.primal s hs U hu h hn hit i hi
  · intro s hs U hu hit
    apply (suffix_iff Z.flip h hn _).mp
    apply sweep_hit _ D Y.flip ok.dual s hs U hu (n-h) (by omega)
    intro y hy i hi
    change Y.dual y i = 0
    have eq : Y.dual y = A.dual y :=
      sweep_fixedDual _ _ _ _ (ok.keepDual s hs y ⟨U,hu,hy⟩)
    rw [eq]
    exact (suffix_iff A h hn y).mpr (hit y hy) i hi

section Distribution
open ExtremalPersistence
variable {A B : Type}

/-- Preserving every individual weight still allows two inputs to collapse.
The successful mass of the original cube need not be a lower bound. -/
theorem collapse :
    let change : Bool → Bool := fun _ => false
    let weight : Bool → Nat := fun _ => 1
    let cube : Bool → Bool := id
    let actual : Bool → Bool := fun _ => false
    let ws := [false,true]
    (∀ x, weight (change x) = weight x) ∧
    (∀ x, cube (change x) = true → actual x = true) ∧
    change false = change true ∧
    mass cube weight (ws.map change) = 0 ∧
    mass actual weight ws < mass cube weight ws := by
  decide

private theorem mass_perm (f : A → Bool) (w : A → Nat)
    {l l' : List A} (h : l.Perm l') : mass f w l = mass f w l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [mass, mass, ih]
  | swap _ _ _ => simp only [mass]; omega
  | trans _ _ left right => exact left.trans right

/-- Strengthening of CCXXX's list comparison. Both masses now use the
same list. A two-sided inverse rules out the constant-map failure. -/
theorem reindexed (s : Change A) (cube actual : A → Bool) (w : A → Nat)
    (same : ∀ a, w (s.run a) = w a)
    (cover : ∀ a, cube (s.run a) = true → actual a = true)
    (l : List A) (nd : l.Nodup) (all : ∀ x, x ∈ l) :
    mass cube w l ≤ mass actual w l := by
  have cmp := comparison cube actual w s.run same cover l
  rw [mass_perm cube w (s.perm l nd all)] at cmp
  exact cmp

/-- Count a proposition by uniform counting measure. -/
noncomputable def count (l : List A) (f : A → Prop) : Nat := by
  classical
  exact l.countP (fun x => decide (f x))

theorem count_cons (x : A) (l : List A) (f : A → Prop) [Decidable (f x)] :
    count (x::l) f = count l f + if f x then 1 else 0 := by
  simp [count,List.countP_cons]

theorem count_congr (l : List A) {f g : A → Prop}
    (h : ∀ x ∈ l, f x ↔ g x) : count l f = count l g := by
  apply List.countP_congr
  simpa using h

theorem count_mono (l : List A) {f g : A → Prop}
    (h : ∀ x, f x → g x) : count l f ≤ count l g := by
  apply List.countP_mono_left
  intro x _
  simpa using h x

theorem count_pos (l : List A) (f : A → Prop) (x : A) (hx : x ∈ l) (ok : f x) :
    0 < count l f := List.countP_pos_iff.mpr ⟨x,hx,by simpa using ok⟩

/-- An enumeration of all embedded objects, without repeats. -/
structure Uniform (A : Type) where
  outcomes : List A
  nd : outcomes.Nodup
  all : ∀ a, a ∈ outcomes

theorem invariant (s : Change A) (u : Uniform A) (f : A → Prop) :
    count u.outcomes (fun x => f (s.run x)) = count u.outcomes f := by
  classical
  have e := (s.perm u.outcomes u.nd u.all).countP_eq (fun x => decide (f x))
  rw [List.countP_map] at e
  exact e

/-- Finiteness via an exhaustive list, possibly with repetitions. -/
def Exhaustible (A : Type) := ∃ l : List A, ∀ x, x ∈ l

namespace Exhaustible

private theorem uniqueList (l : List A) : ∃ t : List A, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨t,nd,eq⟩ := ih
    by_cases h : a ∈ t
    · refine ⟨t,nd,?_⟩
      intro x
      rw [List.mem_cons,← eq]
      exact ⟨Or.inr,fun g => g.elim (fun e => e.symm ▸ h) id⟩
    exact ⟨a::t,List.nodup_cons.mpr ⟨h,nd⟩,fun x => by rw [List.mem_cons,List.mem_cons,eq]⟩

theorem uniform (h : Exhaustible A) : Nonempty (Uniform A) := by
  obtain ⟨l,all⟩ := h
  obtain ⟨t,nd,eq⟩ := uniqueList l
  exact ⟨⟨t,nd,fun x => (eq x).mpr (all x)⟩⟩

theorem fin (m : Nat) : Exhaustible (Fin m) := ⟨List.finRange m,List.mem_finRange⟩

theorem image (h : Exhaustible A) (f : A → B) (onto : ∀ b, ∃ a, f a = b) :
    Exhaustible B := by
  obtain ⟨l,all⟩ := h
  refine ⟨l.map f,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := onto b
  exact List.mem_map.mpr ⟨a,all a,rfl⟩

theorem of_injective (h : Exhaustible A) (f : B → A) (inj : Function.Injective f)
    (defaultValue : B) : Exhaustible B := by
  classical
  let g (x : A) := if e : ∃ b, f b = x then Classical.choose e else defaultValue
  apply h.image g
  intro b
  refine ⟨f b,?_⟩
  have e : ∃ c, f c = f b := ⟨b,rfl⟩
  simp only [g,dite_eq_left e]
  exact inj (Classical.choose_spec e)

private theorem partialFunctions {T : A → Type} (h : ∀ i, Exhaustible (T i))
    (base : ∀ i, T i) (l : List A) :
    ∃ t : List (∀ i, T i), ∀ f : (∀ i, T i), ∃ g ∈ t, ∀ i ∈ l, g i = f i := by
  classical
  induction l with
  | nil => exact ⟨[base], fun _ => ⟨base,List.mem_cons_self,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨t,cover⟩ := ih
    obtain ⟨values,all⟩ := h i
    let put (g : ∀ i, T i) (v : T i) (j : A) : T j :=
      if e : i = j then e ▸ v else g j
    refine ⟨t.flatMap (fun g => values.map (put g)),?_⟩
    intro f
    obtain ⟨g,hg,agree⟩ := cover f
    refine ⟨put g (f i), List.mem_flatMap.mpr
      ⟨g,hg,List.mem_map.mpr ⟨f i,all _,rfl⟩⟩,?_⟩
    intro j hj
    by_cases e : i = j
    · subst j; simp [put]
    simp only [put,dite_eq_right e]
    exact agree j ((List.mem_cons.mp hj).resolve_left (Ne.symm e))

theorem pi {T : A → Type} (ha : Exhaustible A) (h : ∀ i, Exhaustible (T i))
    (base : ∀ i, T i) : Exhaustible (∀ i, T i) := by
  obtain ⟨l,all⟩ := ha
  obtain ⟨t,cover⟩ := partialFunctions h base l
  refine ⟨t,?_⟩
  intro f
  obtain ⟨g,hg,agree⟩ := cover f
  rwa [← show g = f from funext (fun i => agree i (all i))]

end Exhaustible
end Distribution

section UniformFlags
variable {A B : Type}

private theorem split_count (l : List A) {f g h : A → Prop}
    (split : ∀ a, f a ↔ g a ∨ h a) (disjoint : ∀ a, g a → ¬ h a) :
    count l f = count l g + count l h := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [count_cons,count_cons,count_cons,ih]
    have := split a
    have := disjoint a
    split <;> split <;> split <;> grind

/-- Count a union of equal-size fibers. -/
theorem lift_count (l : List A) (u : Uniform B) (f : A → B) (m : Nat)
    (fibers : ∀ b, count l (fun a => f a = b) = m) (P : B → Prop) :
    count l (fun a => P (f a)) = m * count u.outcomes P := by
  classical
  have work (L : List B) (nd : L.Nodup) :
      count l (fun a => f a ∈ L ∧ P (f a)) = m * count L P := by
    induction L with
    | nil =>
      change _ = m * 0
      rw [Nat.mul_zero]
      exact List.countP_eq_zero.mpr (by simp)
    | cons b L ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      by_cases good : P b
      · rw [count_cons,ite_eq_left good,Nat.mul_add,Nat.mul_one,Nat.add_comm,← ih tail,← fibers b]
        apply split_count
        · intro a
          simp only [List.mem_cons]
          by_cases h : f a = b
          · simp [h,good]
          simp [h]
        intro a he hh
        exact absent (he ▸ hh.1)
      rw [count_cons,ite_eq_right good,Nat.add_zero,← ih tail]
      apply count_congr
      intro a _
      by_cases h : f a = b
      · simp [h,good]
      simp [h]
  rw [← work _ u.nd]
  exact count_congr _ fun a _ => ⟨fun p => ⟨u.all _,p⟩,And.right⟩

namespace GL

def identity (K : Type) [CommRing K] (n : Nat) : GL K n :=
  ⟨id,id,fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩

theorem finite (k : Exhaustible K) : Exhaustible (GL K n) := by
  have v : Exhaustible (Vec K n) := (Exhaustible.fin n).pi (fun _ => k) (fun _ => 0)
  exact (v.pi (fun _ => v) (fun _ _ => 0)).of_injective GL.act
    (fun {_ _} eq => GL.ext _ _ (congrFun eq)) (GL.identity _ _)

variable (A : GL K n)

noncomputable def inverse : GL K n where
  act x := Classical.choose (A.onto x)
  dual y := Classical.choose (A.dualOnto y)
  onto x := ⟨A.act x,A.injective (Classical.choose_spec (A.onto (A.act x)))⟩
  dualOnto y := ⟨A.dual y,A.flip.injective (Classical.choose_spec (A.dualOnto (A.dual y)))⟩
  isPair x y := by
    rw [← A.isPair,Classical.choose_spec (A.onto x),Classical.choose_spec (A.dualOnto y)]

theorem act_inverse (x : Vec K n) : A.act (A.inverse.act x) = x :=
  Classical.choose_spec (A.onto x)

theorem inverse_act (x : Vec K n) : A.inverse.act (A.act x) = x :=
  A.injective (A.act_inverse (A.act x))

noncomputable def translate : Change (GL K n) where
  run X := X.mul A
  undo X := X.mul A.inverse
  left X := GL.ext _ _ fun x => congrArg X.act (A.act_inverse x)
  right X := GL.ext _ _ fun x => congrArg X.act (A.inverse_act x)

theorem residual_translate (X Y : GL K n) :
    residual (X.mul A) = residual (Y.mul A) ↔ residual X = residual Y := by
  constructor
  · intro e
    funext h v
    obtain ⟨w,rfl⟩ := A.onto v
    exact congrFun (congrFun e h) w
  intro e
  funext h v
  exact congrFun (congrFun e h) (A.act v)

end GL

/-- A flag is the actual family of nested kernels, forgetting the
choice of ordered basis. Equal families are identified by extensionality. -/
def Flag (K : Type) [CommRing K] (n : Nat) :=
  { w : Nat → Vec K n → Prop // ∃ X : GL K n, residual X = w }

def toFlag (A : GL K n) : Flag K n := ⟨residual A,A,rfl⟩

theorem toFlag_onto (F : Flag K n) : ∃ A, toFlag A = F := by
  obtain ⟨A,h⟩ := F.property
  exact ⟨A,Subtype.ext h⟩

theorem toFlag_ext (A B : GL K n) : toFlag A = toFlag B ↔ residual A = residual B :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

/-- Right translation identifies any two fibers. -/
theorem flag_translate (A B X : GL K n) :
    toFlag ((A.inverse.mul B).translate.run X) = toFlag B ↔ toFlag X = toFlag A := by
  rw [toFlag_ext,toFlag_ext,← GL.residual_translate (A.inverse.mul B) X A]
  have e : A.mul (A.inverse.mul B) = B := GL.ext _ _ fun x => A.act_inverse (B.act x)
  rw [e]
  exact Iff.rfl

theorem uniform_flags (u : Uniform (GL K n)) (F G : Flag K n) :
    count u.outcomes (fun X => toFlag X = F) = count u.outcomes (fun X => toFlag X = G) := by
  obtain ⟨A,rfl⟩ := toFlag_onto F
  obtain ⟨B,rfl⟩ := toFlag_onto G
  rw [← invariant (A.inverse.mul B).translate u (fun X => toFlag X = toFlag B)]
  exact count_congr _ (fun x _ => (flag_translate A B x).symm)

end UniformFlags

section Histories

variable {I : Type} {r : I → Nat}
abbrev Matrices (K : Type) [CommRing K] (r : I → Nat) := ∀ i, GL K (r i)
abbrev Flags (K : Type) [CommRing K] (r : I → Nat) := ∀ i, Flag K (r i)

def forget (A : Matrices K r) : Flags K r := fun i => toFlag (A i)

theorem forget_onto (F : Flags K r) : ∃ A, forget A = F := by
  let A (i : I) := Classical.choose (toFlag_onto (F i))
  exact ⟨A, funext (fun i => Classical.choose_spec (toFlag_onto (F i)))⟩

def productChange (s : ∀ i, Change (GL K (r i))) : Change (Matrices K r) where
  run A i := (s i).run (A i)
  undo A i := (s i).undo (A i)
  left _ := funext (fun i => (s i).left _)
  right _ := funext (fun i => (s i).right _)

/-- The induced law on tuples of flags has equal, positive multiplicity,
even with different ranks in different grades. -/
theorem equal_fibers (u : Uniform (Matrices K r)) :
    ∃ m, 0 < m ∧ ∀ F, count u.outcomes (fun A => forget A = F) = m := by
  let B : Matrices K r := fun i => GL.identity K (r i)
  refine ⟨_,count_pos u.outcomes (fun A => forget A = forget B) B (u.all B) rfl,?_⟩
  intro F
  obtain ⟨A,rfl⟩ := forget_onto F
  let t := productChange (fun i => ((A i).inverse.mul (B i)).translate)
  rw [← invariant t u (fun X => forget X = forget B)]
  apply count_congr
  intro X _
  constructor
  · intro eq
    exact funext fun i => (flag_translate (A i) (B i) (X i)).mpr (congrFun eq i)
  intro eq
  exact funext fun i => (flag_translate (A i) (B i) (X i)).mp (congrFun eq i)

/-- A family of subspaces is used only via its containment tests.
The formal statement is stronger and permits arbitrary sets. -/
abbrev Family (K : Type) (n : Nat) := (Vec K n → Prop) → Prop

def Assigned (L : List (Slot K n)) (W : Family K n) : Prop :=
  ∀ U, W U → ∃ s ∈ L, ∃ V, s.family V ∧ ∀ v, V v → U v

def Hit (W : Family K n) (S : Vec K n → Prop) : Prop :=
  ∃ U, W U ∧ ∀ x, U x → S x

/-- It suffices to hit the generating coordinate vector. -/
def coordinates (K : Type) [CommRing K] (n : Nat) : Family K n :=
  fun U => ∃ i : Fin n, U = (fun x => x = axis i)

theorem coordinate_hit (S : Vec K n → Prop) (i : Fin n) (h : S (axis i)) :
    Hit (coordinates K n) S :=
  ⟨_,⟨i,rfl⟩,fun _ e => e.symm ▸ h⟩

/-- A fixed interleaving specifies the local times to test at each
selected cut. The tests can be arbitrary, including multiple times
and both incident sides of one grade. -/
def passes (test : I → I → Nat → Nat → Prop)
    (primal dual : ∀ i, Family K (r i)) (F : Flags K r) : Prop :=
  ∀ i j a b, test i j a b → a ≤ r i → b ≤ r j →
    ¬ (Hit (dual i) (annihilator ((F i).val a)) ∧ Hit (primal j) ((F j).val b))

def cubicPass (test : I → I → Nat → Nat → Prop) (F : Flags K r) : Prop :=
  passes test (fun i => coordinates K (r i)) (fun i => coordinates K (r i)) F

variable (test : I → I → Nat → Nat → Prop)
    (primal dual : ∀ i, Family K (r i))
    (P D : ∀ i, List (Slot K (r i)))

theorem covers_history (ok : ∀ i, Compatible (P i) (D i))
    (pr : ∀ i, Assigned (P i) (primal i)) (du : ∀ i, Assigned (D i) (dual i))
    (A : Matrices K r) :
    cubicPass test (forget ((productChange (fun i => couple (P i) (D i))).run A)) →
    passes test primal dual (forget A) := by
  intro safe i j a b selected ha hb bad
  obtain ⟨⟨U,hu,left⟩,⟨V,hv,right⟩⟩ := bad
  obtain ⟨s,hs,S,hS,subS⟩ := du i U hu
  obtain ⟨t,ht,T,hT,subT⟩ := pr j V hv
  apply safe i j a b selected ha hb
  exact ⟨coordinate_hit _ s.key
      ((simultaneous (ok i) (A i) a ha).2 s hs S hS (fun x hx => left x (subS x hx))),
    coordinate_hit _ t.key
      ((simultaneous (ok j) (A j) b hb).1 t ht T hT (fun x hx => right x (subT x hx)))⟩

/-- Uniform count of **untransformed flag tuples**. Both the coupling
and the transfer from representatives to the quotient are proved. -/
theorem flag_comparison (finiteK : Exhaustible K) (finiteI : Exhaustible I)
    (ok : ∀ i, Compatible (P i) (D i))
    (pr : ∀ i, Assigned (P i) (primal i)) (du : ∀ i, Assigned (D i) (dual i))
    (u : Uniform (Flags K r)) :
    count u.outcomes (cubicPass test) ≤ count u.outcomes (passes test primal dual) := by
  have mats : Exhaustible (Matrices K r) :=
    finiteI.pi (fun i => GL.finite (n := r i) finiteK) (fun _ => GL.identity _ _)
  obtain ⟨v⟩ := mats.uniform
  obtain ⟨m,hm,fibers⟩ := equal_fibers v
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← lift_count v.outcomes u forget m fibers,← lift_count v.outcomes u forget m fibers]
  let s := productChange (fun i => couple (P i) (D i))
  rw [← invariant s v (fun X => cubicPass test (forget X))]
  exact count_mono _ (covers_history test primal dual P D ok pr du)

/-- The concrete residue ring, arbitrary positive modulus including
every prime. No finite-sample enumeration or division algorithm is assumed. -/
theorem mod_comparison {p d : Nat} [NeZero p] {r : Fin d → Nat}
    (test : Fin d → Fin d → Nat → Nat → Prop)
    (primal dual : ∀ i, Family (Fin p) (r i))
    (P D : ∀ i, List (Slot (Fin p) (r i)))
    (ok : ∀ i, Compatible (P i) (D i))
    (pr : ∀ i, Assigned (P i) (primal i)) (du : ∀ i, Assigned (D i) (dual i)) :
    Nonempty (Uniform (Flags (Fin p) r)) ∧
    ∀ u : Uniform (Flags (Fin p) r),
      count u.outcomes (cubicPass test) ≤ count u.outcomes (passes test primal dual) := by
  have mats : Exhaustible (Matrices (Fin p) r) :=
    (Exhaustible.fin d).pi (fun i => GL.finite (n := r i) (Exhaustible.fin p))
      (fun _ => GL.identity _ _)
  exact ⟨(mats.image forget forget_onto).uniform,flag_comparison test primal dual P D
    (Exhaustible.fin p) (Exhaustible.fin d) ok pr du⟩

end Histories

/-! CCXXX §10. Compress one internal flag in a sum over complete
histories. Both adjacent tests and every prefix see that same flag.
The cumulative counts below are defined by incidence, independently
of the Gaussian formula used to compute them in Python. -/
namespace JointEndpoints

def dual (F : Flag K n) (h : Nat) :=
  Hit (coordinates K n) (annihilator (F.val h))

def primal (F : Flag K n) (h : Nat) :=
  Hit (coordinates K n) (F.val h)

private theorem nested (F : Flag K n) {i j : Nat} (le : i ≤ j) :
    ∀ x, F.val j x → F.val i x := by
  obtain ⟨X,rfl⟩ := toFlag_onto F
  intro x hx k hk
  exact hx k (Nat.lt_of_lt_of_le hk le)

private theorem dual_mono (F : Flag K n) {i j : Nat} (le : i ≤ j) :
    dual F i → dual F j := by
  rintro ⟨U,coord,hit⟩
  exact ⟨U,coord,fun y hy x hx => hit y hy x (nested F le x hx)⟩

private theorem primal_anti (F : Flag K n) {i j : Nat} (le : i ≤ j) :
    primal F j → primal F i := by
  rintro ⟨U,coord,hit⟩
  exact ⟨U,coord,fun x hx => nested F le x (hit x hx)⟩

private theorem transition (P : Nat → Prop)
    (mono : ∀ {i j}, i ≤ j → P i → P j) (start : ¬ P 0) (stop : P n) :
    ∃ a < n, ∀ h, P h ↔ a < h := by
  induction n with
  | zero => exact (start stop).elim
  | succ k ih =>
    by_cases earlier : P k
    · obtain ⟨a,ha,ok⟩ := ih earlier
      exact ⟨a,by omega,ok⟩
    refine ⟨k,by omega,fun h => ⟨fun ph => ?_,fun lt => mono lt stop⟩⟩
    by_cases le : h ≤ k
    · exact (earlier (mono le ph)).elim
    omega

/-- Zero-based row a means the first dual hit is at a+1.
Column b is the last primal hit. Both are extracted from F. -/
theorem pair (nz : (0 : K) ≠ 1) (pos : 0 < n) (F : Flag K n) :
    ∃ a < n, ∃ b < n, dual F = (fun h => a < h) ∧ primal F = (fun h => h ≤ b) := by
  obtain ⟨X,rfl⟩ := toFlag_onto F
  let i : Fin n := ⟨0,pos⟩
  have full (x) : (toFlag X).val 0 x := fun j hj => (Nat.not_lt_zero j.val hj).elim
  have empty (y) : annihilator ((toFlag X).val n) y := by
    apply (suffix_iff X n (Nat.le_refl _) y).mp
    intro j hj
    change n - (n - n) ≤ j.val at hj
    omega
  have impossible (j : Fin n) : dot (axis j) (axis j) ≠ (0 : K) := by
    rw [dot_axis,axis,ite_eq_left rfl]
    exact Ne.symm nz
  have start : ¬ dual (toFlag X) 0 := by
    rintro ⟨_,⟨j,rfl⟩,hit⟩
    exact impossible j (hit _ rfl _ (full _))
  have stop : ¬ primal (toFlag X) n := by
    rintro ⟨_,⟨j,rfl⟩,hit⟩
    exact impossible j (empty _ _ (hit _ rfl))
  obtain ⟨a,ha,left⟩ := transition (dual (toFlag X)) (dual_mono _) start
    (show dual (toFlag X) n from coordinate_hit _ i (empty _))
  obtain ⟨b,hb,right⟩ := transition (fun h => ¬ primal (toFlag X) h)
    (fun le miss hit => miss (primal_anti _ le hit))
    (fun miss => miss (coordinate_hit _ i (full _))) stop
  refine ⟨a,ha,b,hb,funext fun h => propext (left h),funext fun h => propext ?_⟩
  exact ⟨fun hit => Nat.le_of_not_gt (fun gt => (right h).mpr gt hit),
    fun le => Classical.byContradiction fun miss => Nat.not_lt_of_le le ((right h).mp miss)⟩

noncomputable def cumulative (L : List (Flag K n)) (x y : Nat) :=
  count L (fun F => dual F x ∧ primal F y)

/-- Add both positive corners before subtracting, so natural subtraction
cannot truncate an intermediate difference. -/
def cell (C : Nat → Nat → Nat) (a b : Nat) :=
  C (a+1) b + C a (b+1) - (C a b + C (a+1) (b+1))

def atPair (F : Flag K n) (a b : Nat) :=
  (dual F (a+1) ∧ ¬ dual F a) ∧ primal F b ∧ ¬ primal F (b+1)

theorem finite_difference (L : List (Flag K n)) (a b : Nat) :
    cell (cumulative L) a b = count L (fun F => atPair F a b) := by
  let row (y : Nat) := count L (fun F => (dual F (a+1) ∧ ¬ dual F a) ∧ primal F y)
  have step (y) : cumulative L (a+1) y = cumulative L a y + row y := by
    apply split_count
    · intro F
      have := dual_mono F (Nat.le_succ a)
      grind
    exact fun _ h hh => hh.1.2 h.1
  have col : row b = row (b+1) + count L (fun F => atPair F a b) := by
    apply split_count
    · intro F
      have := primal_anti F (Nat.le_succ b)
      unfold atPair
      grind
    exact fun _ h hh => hh.2.2 h.2
  unfold cell
  rw [step,step,col]
  omega

private def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumTo f k + f k

private theorem sum_add (f g : Nat → Nat) (k) :
    sumTo (fun i => f i + g i) k = sumTo f k + sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumTo,ih]; omega

private theorem sum_pick (f : Nat → Nat) (k x : Nat) :
    sumTo (fun i => if i = x then f i else 0) k = if x < k then f x else 0 := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    rw [sumTo,ih]
    by_cases h : k = x
    · simp [h]
    simp only [ite_eq_right h,Nat.add_zero,show (x < k+1) = (x < k) from propext (by omega)]

private theorem sum_zero (k : Nat) : sumTo (fun _ => 0) k = 0 := by
  induction k <;> simp [sumTo, *]

/-- The caller can test any number of prefixes, on either side of the
grade. W can include the lift weights and the sum over other grades. -/
abbrev Weight := (Nat → Prop) → (Nat → Prop) → Nat

def tabulate (n : Nat) (C : Nat → Nat → Nat) (W : Weight) :=
  sumTo (fun a => sumTo (fun b =>
    cell C a b * W (fun h => a < h) (fun h => h ≤ b)) n) n

private theorem insert (nz : (0 : K) ≠ 1) (pos : 0 < n) (F : Flag K n)
    (L : List (Flag K n)) (W : Weight) :
    tabulate n (cumulative (F :: L)) W =
      tabulate n (cumulative L) W + W (dual F) (primal F) := by
  classical
  obtain ⟨x,hx,y,hy,D,P⟩ := pair nz pos F
  have delta (a b) : cell (cumulative (F :: L)) a b =
      cell (cumulative L) a b + if a = x ∧ b = y then 1 else 0 := by
    rw [finite_difference,finite_difference,count_cons]
    have eq : atPair F a b ↔ a = x ∧ b = y := by
      unfold atPair
      rw [D,P]
      omega
    by_cases h : atPair F a b
    · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
    rw [ite_eq_right h,ite_eq_right (mt eq.mpr h)]
  let w (a b : Nat) := W (fun h => a < h) (fun h => h ≤ b)
  have row (a) : sumTo (fun b => cell (cumulative (F :: L)) a b * w a b) n =
      sumTo (fun b => cell (cumulative L) a b * w a b) n +
        if a = x then w a y else 0 := by
    simp only [delta,Nat.add_mul,sum_add]
    by_cases ha : a = x
    · have pick (i : Nat) : (if i = y then 1 else 0) * w x i = (if i = y then w x i else 0) := by
        split <;> simp
      simp only [ha,true_and,pick,sum_pick,ite_eq_left hy,ite_true]
    simp [ha,sum_zero]
  unfold tabulate
  change sumTo (fun a => sumTo (fun b => cell (cumulative (F :: L)) a b * w a b) n) n = _
  rw [D,P]
  simp only [row,sum_add,sum_pick,ite_eq_left hx]
  rfl

/-- Exact elimination of one internal flag sum by a joint table.
For a complete enumeration use the outcomes of a Uniform flag law.
The equality holds even on partial lists and with multiplicities. -/
theorem compress (nz : (0 : K) ≠ 1) (pos : 0 < n) (L : List (Flag K n)) (W : Weight) :
    tabulate n (cumulative L) W = (L.map (fun F => W (dual F) (primal F))).sum := by
  induction L with
  | nil =>
    have zero (a b) : cell (cumulative ([] : List (Flag K n))) a b = 0 := rfl
    simp only [tabulate,zero,Nat.zero_mul,sum_zero,List.map_nil,List.sum_nil]
  | cons F L ih =>
    rw [insert nz pos,ih,List.map_cons,List.sum_cons,Nat.add_comm]

/-- Minimum required right count after x left drops. Off the
certified set, one left drop forces every right drop. -/
def required (useAxes : Bool) (a b width x : Nat) :=
  if useAxes then (if x < a then 0 else b+1)
  else (if x = 0 then 0 else width)

/-- Choose one pair per grade, independently of the words, prefix
times and selected cuts. The middle grade supplies both the column on
its incoming cut and the row on its outgoing cut. -/
theorem prerequisites {I : Type} {r : I → Nat}
    (nz : (0 : K) ≠ 1) (pos : ∀ i, 0 < r i) (F : Flags K r) :
    ∃ A B : I → Nat, (∀ i, 1 ≤ A i ∧ A i ≤ r i ∧ B i < r i) ∧
      ∀ (i j : I) (x y : Nat) (useAxes : Bool), y ≤ r j →
        ((useAxes = true → ¬ (dual (F i) x ∧ primal (F j) y)) ∧
         (useAxes ≠ true → x = 0 ∨ y = r j) ↔
         required useAxes (A i) (B j) (r j) x ≤ y) := by
  have one (i) : ∃ t : Nat × Nat, t.1 < r i ∧ t.2 < r i ∧
      dual (F i) = (fun h => t.1 < h) ∧ primal (F i) = (fun h => h ≤ t.2) := by
    obtain ⟨a,ha,b,hb,D,P⟩ := pair nz (pos i) (F i)
    exact ⟨(a,b),ha,hb,D,P⟩
  let t (i) := Classical.choose (one i)
  have spec (i) := Classical.choose_spec (one i)
  refine ⟨fun i => (t i).1 + 1, fun i => (t i).2,
    fun i => ⟨Nat.succ_pos _,(spec i).1,(spec i).2.1⟩,?_⟩
  intro i j x y useAxes bound
  rw [(spec i).2.2.1,(spec j).2.2.2]
  cases useAxes <;> simp [required,t] <;> split <;> omega

end JointEndpoints
end LatticeFiltration.AdaptiveFlags
