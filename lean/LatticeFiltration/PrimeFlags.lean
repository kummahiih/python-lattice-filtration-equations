import HermiteClassification

/-!
CCXXIX §5. In an integral basis an intermediate lattice is an additive
subgroup of the coordinate group containing all multiples of p.
Use actual coset representatives for the index, and the operations on
Fin p (addition and multiplication modulo p) for the residual spaces.
The coordinate set may be Fin d, or a sum indexing an adapted basis.
No metric enters this counting problem.
-/

namespace LatticeFiltration.PrimeFlags

abbrev Vec (I : Type) := I → Int
variable {I J : Type} {p n m : Nat}

def lin (x : Vec I) (k : Int) (y : Vec I) : Vec I := fun i => x i - k*y i
def mul (k : Int) (x : Vec I) : Vec I := fun i => k*x i
def diff (x y : Vec I) : Vec I := fun i => x i - y i
def plus (x y : Vec I) : Vec I := fun i => x i + y i
def origin : Vec I := fun _ => 0

structure Intermediate (p : Nat) (I : Type) where
  mem : Vec I → Prop
  closed : ∀ {x y}, mem x → mem y → ∀ k, mem (lin x k y)
  multiples : ∀ x, mem (mul p x)

variable {S T U : Intermediate p I}

theorem ext (h : ∀ x, S.mem x ↔ T.mem x) : S = T := by
  cases S
  cases T
  simp only [Intermediate.mk.injEq]
  exact funext fun x => propext (h x)

theorem Intermediate.zero (S : Intermediate p I) : S.mem origin := by
  rw [← show mul p (origin : Vec I) = origin by funext i; simp [mul,origin]]
  exact S.multiples origin

theorem Intermediate.sub {x y : Vec I} (hx : S.mem x) (hy : S.mem y) :
    S.mem (diff x y) := by
  rw [← show lin x 1 y = diff x y by funext i; simp [lin,diff]]
  exact S.closed hx hy 1

theorem Intermediate.add {x y : Vec I} (hx : S.mem x) (hy : S.mem y) :
    S.mem (plus x y) := by
  rw [← show lin x (-1) y = plus x y by funext i; simp [lin,plus]]
  exact S.closed hx hy (-1)

theorem Intermediate.scale {x : Vec I} (hx : S.mem x) (k : Int) : S.mem (mul k x) := by
  rw [← show lin origin (-k) x = mul k x by funext i; simp only [lin,mul,origin]; grind]
  exact S.closed S.zero hx (-k)

theorem Intermediate.shift {x y : Vec I} (hy : S.mem y) : S.mem (diff x y) ↔ S.mem x := by
  refine ⟨fun h => ?_, fun h => S.sub h hy⟩
  rw [← show plus (diff x y) y = x by funext i; simp [diff,plus]]
  exact S.add h hy

def top (p : Nat) (I : Type) : Intermediate p I :=
  ⟨fun _ => True, fun _ _ _ => trivial, fun _ => trivial⟩

def bottom (p : Nat) (I : Type) : Intermediate p I where
  mem x := ∃ y, x = mul p y
  closed := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ k
    exact ⟨lin x k y, by funext i; simp only [lin,mul]; grind⟩
  multiples x := ⟨x,rfl⟩

def Incl (S T : Intermediate p I) : Prop := ∀ ⦃x⦄, S.mem x → T.mem x

/-- All representatives lie in T, cover T modulo S, and are pairwise
distinct modulo S. -/
structure Reps (S T : Intermediate p I) (r : List (Vec I)) : Prop where
  inside : ∀ x ∈ r, T.mem x
  cover : ∀ x, T.mem x → ∃ y ∈ r, S.mem (diff x y)
  apart : r.Pairwise (fun x y => ¬ S.mem (diff x y))

def Index (S T : Intermediate p I) (n : Nat) : Prop :=
  Incl S T ∧ ∃ r, Reps S T r ∧ r.length = n

abbrev Step (S T : Intermediate p I) := Index S T p

/-- Complete histories are recorded upwards, omitting the fixed bottom.
Reverse the list of steps to read deletions as in the chapter. -/
def Path : Intermediate p I → List (Intermediate p I) → Prop
  | S, [] => S = top p I
  | S, T :: ts => Step S T ∧ Path T ts

def Chains (p : Nat) (I : Type) := { l : List (Intermediate p I) // Path (bottom p I) l }

section Reduction
variable [NeZero p]

def rem (p : Nat) [NeZero p] (x : Int) : Fin p :=
  ⟨(x % p).toNat, by
    have hp := NeZero.ne p
    have := Int.emod_lt_of_pos x (show (0:Int) < p by have := NeZero.ne p; omega)
    omega⟩

theorem rem_val (x : Int) : ((rem p x).val : Int) = x % p := by
  have := Int.emod_nonneg x (show (p : Int) ≠ 0 by have := NeZero.ne p; omega)
  simp only [rem]; omega

theorem rem_rep (a : Fin p) : rem p a.val = a := by
  apply Fin.ext
  have h := rem_val (p := p) a.val
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem rem_add (x y : Int) : rem p (x+y) = rem p x + rem p y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,rem_val,rem_val,rem_val,← Int.add_emod]

theorem rem_mul (x y : Int) : rem p (x*y) = rem p x * rem p y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Fin.val_mul,Int.natCast_emod,Int.natCast_mul,rem_val,rem_val,rem_val,← Int.mul_emod]

theorem rem_sub (x y : Int) : rem p (x-y) = rem p x - rem p y := by
  have h := rem_add (p:=p) (x-y) y
  rw [Int.sub_add_cancel] at h
  grind

abbrev Residual (p : Nat) (I : Type) := I → Fin p

def reduce (p : Nat) [NeZero p] (x : Vec I) : Residual p I := fun i => rem p (x i)
def lift (a : Residual p I) : Vec I := fun i => (a i).val
def minus (x y : Residual p I) : Residual p I := fun i => x i - y i

@[simp] theorem reduce_lift (a : Residual p I) : reduce p (lift a) = a :=
  funext fun _ => rem_rep _

@[simp] theorem reduce_diff (x y : Vec I) :
    reduce p (diff x y) = minus (reduce p x) (reduce p y) :=
  funext fun _ => rem_sub _ _

theorem kernel (x : Vec I) :
    reduce p x = (fun _ => 0) ↔ (bottom p I).mem x := by
  constructor
  · intro h
    have hc (i : I) : (p : Int) ∣ x i := by
      apply Int.dvd_of_emod_eq_zero
      rw [← rem_val, show rem p (x i) = 0 from congrFun h i]
      simp
    exact ⟨fun i => (hc i).choose, funext fun i => (hc i).choose_spec⟩
  · rintro ⟨y,rfl⟩
    funext i
    apply Fin.ext
    have hv := rem_val (p:=p) (mul p y i)
    simp [mul] at hv
    simpa [reduce,mul] using hv

theorem congruent (S : Intermediate p I) {x y : Vec I} (h : reduce p x = reduce p y) :
    S.mem x ↔ S.mem y := by
  have e : reduce p (diff x y) = (fun _ => 0) := by
    rw [reduce_diff, h]
    funext i
    simp only [minus]
    grind
  obtain ⟨z,hz⟩ := (kernel _).mp e
  have d : S.mem (diff x y) := hz.symm ▸ S.multiples z
  constructor
  · intro hx
    have eq : diff x (diff x y) = y := by funext i; simp only [diff]; omega
    exact eq ▸ S.sub hx d
  · intro hy
    exact (S.shift hy).mp d

structure Space (p : Nat) [NeZero p] (I : Type) where
  mem : Residual p I → Prop
  zero : mem (fun _ => 0)
  closed : ∀ {x y}, mem x → mem y → ∀ k : Fin p, mem (fun i => x i - k*y i)

theorem space_ext {X Y : Space p I} (h : ∀ x, X.mem x ↔ Y.mem x) : X = Y := by
  cases X
  cases Y
  simp only [Space.mk.injEq]
  exact funext fun x => propext (h x)

theorem reduce_lin (x y : Vec I) (k : Int) :
    reduce p (lin x k y) = (fun i => reduce p x i - rem p k * reduce p y i) := by
  funext i
  simp only [reduce,lin,rem_sub,rem_mul]

def image (S : Intermediate p I) : Space p I where
  mem a := ∃ x, S.mem x ∧ reduce p x = a
  zero := ⟨_, S.multiples origin, (kernel _).mpr ⟨origin,rfl⟩⟩
  closed := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ k
    exact ⟨_, S.closed hx hy k.val, by rw [reduce_lin,rem_rep]⟩

def preimage (X : Space p I) : Intermediate p I where
  mem x := X.mem (reduce p x)
  closed := by
    intro x y hx hy k
    rw [reduce_lin]
    exact X.closed hx hy _
  multiples x := by rw [(kernel _).mpr ⟨x,rfl⟩]; exact X.zero

@[simp] theorem reduce_mem (S : Intermediate p I) (x : Vec I) :
    (image S).mem (reduce p x) ↔ S.mem x := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (congruent S e).mp hy
  · exact fun h => ⟨x,h,rfl⟩

@[simp] theorem preimage_image (S : Intermediate p I) : preimage (image S) = S :=
  ext (reduce_mem S)

@[simp] theorem image_preimage (X : Space p I) : image (preimage X) = X := by
  apply space_ext
  intro x
  rw [← reduce_lift x,reduce_mem]
  rfl

def full (p : Nat) [NeZero p] (I : Type) : Space p I :=
  ⟨fun _ => True,trivial,fun _ _ _ => trivial⟩

def trivialSpace (p : Nat) [NeZero p] (I : Type) : Space p I :=
  ⟨fun x => x = (fun _ => 0),rfl,by
    rintro _ _ rfl rfl k
    funext i
    grind⟩

@[simp] theorem image_top : image (top p I) = full p I := by
  apply space_ext
  intro x
  rw [← reduce_lift x,reduce_mem]
  rfl

@[simp] theorem image_bottom : image (bottom p I) = trivialSpace p I := by
  apply space_ext
  intro x
  rw [← reduce_lift x,reduce_mem]
  exact (kernel _).symm

/-- A hyperplane has a quotient of order p. We give an independent
single-generator criterion for this condition below. -/
def ResidueIndex (X Y : Space p I) (n : Nat) : Prop :=
  (∀ ⦃x⦄, X.mem x → Y.mem x) ∧ ∃ r : List (Residual p I),
    (∀ x ∈ r, Y.mem x) ∧ (∀ x, Y.mem x → ∃ y ∈ r, X.mem (minus x y)) ∧
    r.Pairwise (fun x y => ¬ X.mem (minus x y)) ∧ r.length = n

theorem index_image : ResidueIndex (image S) (image T) n ↔ Index S T n := by
  constructor
  · rintro ⟨le,r,hr,cover,sep,len⟩
    refine ⟨fun x hx => (reduce_mem T x).mp (le ((reduce_mem S _).mpr hx)),
      r.map lift, ⟨?_,?_,?_⟩, by simpa⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rw [← reduce_mem,reduce_lift]
      exact hr a ha
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := cover _ ((reduce_mem T x).mpr hx)
      refine ⟨lift y,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
      rw [← reduce_mem,reduce_diff,reduce_lift]
      exact hxy
    · apply List.pairwise_map.mpr
      exact sep.imp (by
        intro a b h
        rw [← reduce_mem,reduce_diff,reduce_lift,reduce_lift]
        exact h)
  · rintro ⟨le,r,⟨hr,cover,sep⟩,len⟩
    refine ⟨?_,r.map (reduce p),?_,?_,?_,by simpa⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,le hx,rfl⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (reduce_mem T _).mpr (hr a ha)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy⟩ := cover x hx
      exact ⟨reduce p y,List.mem_map.mpr ⟨y,hy,rfl⟩,
        by rw [← reduce_diff,reduce_mem]; exact hxy⟩
    · exact List.pairwise_map.mpr (sep.imp (by
        intro a b h
        rw [← reduce_diff,reduce_mem]
        exact h))

def FlagPath : Space p I → List (Space p I) → Prop
  | X, [] => X = full p I
  | X, Y :: ys => ResidueIndex X Y p ∧ FlagPath Y ys

def CompleteFlags (p : Nat) [NeZero p] (I : Type) :=
  { l : List (Space p I) // FlagPath (trivialSpace p I) l }

theorem path_image (S : Intermediate p I) (xs : List (Intermediate p I)) :
    FlagPath (image S) (xs.map image) ↔ Path S xs := by
  induction xs generalizing S with
  | nil =>
    simp only [List.map_nil,FlagPath,Path]
    refine ⟨fun h => ?_,fun h => h ▸ image_top⟩
    exact (preimage_image S).symm.trans (by rw [h,← image_top,preimage_image])
  | cons T ts ih => simp only [List.map_cons,FlagPath,Path,Step,index_image,ih]

def toFlag (xs : Chains p I) : CompleteFlags p I :=
  ⟨xs.val.map image, by rw [← image_bottom,path_image]; exact xs.property⟩

def toChain (ys : CompleteFlags p I) : Chains p I :=
  ⟨ys.val.map preimage, by
    rw [← path_image,image_bottom,List.map_map]
    simpa [Function.comp_def] using ys.property⟩

/-- Actual subgroups and subspaces, with no choice of weights. The
index equivalence also applies to partial flags with larger drops. -/
theorem chain_flag_bijection :
    (∀ xs : Chains p I, toChain (toFlag xs) = xs) ∧
    (∀ ys : CompleteFlags p I, toFlag (toChain ys) = ys) := by
  constructor <;> intro z <;> apply Subtype.ext <;>
    simp [toChain,toFlag,List.map_map,Function.comp_def]

end Reduction
section Cosets

/-- A prime in the usual divisor sense. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Scalar cancellation in M/S. Apply the integer ideal argument to
the annihilator of x. -/
theorem cancel (hp : Prime p) {x : Vec I} (hx : ¬ S.mem x) (k : Int) :
    S.mem (mul k x) ↔ (p : Int) ∣ k := by
  let P (a : Int) := S.mem (mul a x)
  have hc : ∀ a b, P a → P b → ∀ u, P (a-u*b) := by
    intro a b ha hb u
    unfold P
    rw [show mul (a-u*b) x = lin (mul a x) u (mul b x) by
      funext i; simp only [mul,lin]; grind]
    exact S.closed ha hb u
  have hp0 := hp.1
  obtain ⟨a,ha,hA,least⟩ :=
    HermiteClassification.least_positive P ⟨p,by omega,S.multiples x⟩
  have hd (b : Int) (hb : P b) : a ∣ b :=
    HermiteClassification.divides_member P a b ha hA hb hc least
  have da : a.toNat ∣ p := Int.ofNat_dvd.mp (by
    rw [show (a.toNat : Int) = a by omega]
    exact hd p (S.multiples x))
  rcases hp.2 _ da with h | h
  · have e : mul a x = x := by rw [show a = 1 by omega]; funext i; simp [mul]
    exact False.elim (hx (e ▸ (show S.mem (mul a x) from hA)))
  · have e : a = (p : Int) := by omega
    refine ⟨fun h => e ▸ hd k h,?_⟩
    rintro ⟨b,rfl⟩
    rw [show mul (p*b) x = mul p (mul b x) by funext i; simp [mul,Int.mul_assoc]]
    exact S.multiples _

def adjoin (S : Intermediate p I) (x : Vec I) : Intermediate p I where
  mem y := ∃ k, S.mem (lin y k x)
  closed := by
    rintro y z ⟨a,ha⟩ ⟨b,hb⟩ k
    refine ⟨a-k*b,?_⟩
    rw [show lin (lin y k z) (a-k*b) x = lin (lin y a x) k (lin z b x) by
      funext i; simp only [lin]; grind]
    exact S.closed ha hb _
  multiples y := ⟨0,by
    rw [show lin (mul p y) 0 x = mul p y by funext i; simp [lin]]
    exact S.multiples y⟩

theorem incl_adjoin (S : Intermediate p I) (x : Vec I) : Incl S (adjoin S x) :=
  fun y hy => ⟨0, by rw [show lin y 0 x = y by funext i; simp [lin]]; exact hy⟩

theorem mem_adjoin (S : Intermediate p I) (x : Vec I) : (adjoin S x).mem x :=
  ⟨1,by rw [show lin x 1 x = origin by funext i; simp [lin,origin]]; exact S.zero⟩

theorem adjoin_le {x : Vec I} (h : Incl S T) (hx : T.mem x) : Incl (adjoin S x) T := by
  rintro y ⟨k,hk⟩
  rw [← show lin (lin y k x) (-k) x = y by funext i; simp only [lin]; grind]
  exact T.closed (h hk) hx _

theorem adjoin_step (hp : Prime p) {x : Vec I} (hx : ¬ S.mem x) : Step S (adjoin S x) := by
  have hp0 := hp.1
  refine ⟨incl_adjoin S x, (List.finRange p).map (fun i => mul i.val x),
    ⟨?_,?_,?_⟩,by simp⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (adjoin S x).scale (mem_adjoin _ _) _
  · rintro y ⟨k,hk⟩
    haveI : NeZero p := ⟨by omega⟩
    refine ⟨_,List.mem_map.mpr ⟨rem p k,List.mem_finRange _,rfl⟩,?_⟩
    have h := S.multiples (mul (k / p) x)
    rw [show diff y (mul (rem p k).val x) =
        plus (lin y k x) (mul p (mul (k / p) x)) by
      funext i; simp only [diff,mul,lin,plus,rem_val]
      have := Int.emod_add_mul_ediv k p
      grind]
    exact S.add hk h
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange p)
    intro a b ne eq
    rw [show diff (mul a.val x) (mul b.val x) = mul ((a.val:Int)-b.val) x by
      funext i; simp [mul,diff,Int.sub_mul], cancel hp hx] at eq
    have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd eq)
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

def cosets (S : Intermediate p I) : Setoid (Vec I) where
  r x y := S.mem (diff x y)
  iseqv := by
    constructor
    · intro x
      rw [show diff x x = origin by funext i; simp [diff,origin]]
      exact S.zero
    · intro x y h
      rw [← show mul (-1) (diff x y) = diff y x by funext i; simp only [mul,diff]; grind]
      exact S.scale h _
    · intro x y z h k
      rw [← show plus (diff x y) (diff y z) = diff x z by funext i; simp only [plus,diff]; grind]
      exact S.add h k

def label (S : Intermediate p I) (x : Vec I) : Quotient (cosets S) := Quotient.mk _ x

theorem eq_label {x y : Vec I} : label S x = label S y ↔ S.mem (diff x y) :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (cosets S) x y h⟩

theorem Reps.labels {r : List (Vec I)} (h : Reps S T r) (le : Incl S T) :
    (r.map (label S)).Nodup ∧ ∀ x, label S x ∈ r.map (label S) ↔ T.mem x := by
  refine ⟨List.pairwise_map.mpr (h.apart.imp (fun ne eq => ne (eq_label.mp eq))),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hx
    have d := eq_label.mp e.symm
    exact (T.shift (h.inside a ha)).mp (le d)
  · intro hx
    obtain ⟨a,ha,e⟩ := h.cover _ hx
    exact List.mem_map.mpr ⟨a,ha,(eq_label.mpr e).symm⟩

theorem equal_index (h : Index S T n) (k : Index S U n) (e : Incl T U) : T = U := by
  classical
  obtain ⟨ht,r,hr,er⟩ := h
  obtain ⟨hu,s,hs,es⟩ := k
  obtain ⟨nd,cr⟩ := hr.labels ht
  obtain ⟨_,cs⟩ := hs.labels hu
  apply ext
  intro x
  refine ⟨fun hx => e hx,fun hx => ?_⟩
  apply Classical.byContradiction
  intro hn
  have nd' := List.nodup_cons.mpr (And.intro (mt (cr x).mp hn) nd)
  have sub : label S x :: r.map (label S) ⊆ s.map (label S) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (cs x).mpr hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (cs _).mpr (e (hr.inside z hz))
  have := nd'.length_le_of_subset sub
  simp only [List.length_cons,List.length_map,er,es] at this
  omega

theorem index_refl (S : Intermediate p I) : Index S S 1 := by
  refine ⟨fun _ h => h,[origin],⟨?_,?_,by simp⟩,rfl⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact S.zero
  · exact fun x hx => ⟨origin,by simp,S.sub hx S.zero⟩

theorem index_unique (h : Index S T n) (k : Index S T m) : n = m := by
  obtain ⟨ht,r,hr,er⟩ := h
  obtain ⟨hu,s,hs,es⟩ := k
  obtain ⟨nd,cr⟩ := hr.labels ht
  obtain ⟨nd',cs⟩ := hs.labels hu
  have sub : r.map (label S) ⊆ s.map (label S) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (cs _).mpr (hr.inside z hz)
  have sup : s.map (label S) ⊆ r.map (label S) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact (cr _).mpr (hs.inside z hz)
  have h₁ := nd.length_le_of_subset sub
  have h₂ := nd'.length_le_of_subset sup
  simp only [List.length_map,er,es] at h₁ h₂
  omega

theorem outside (hp : Prime p) (h : Step S T) : ∃ x, T.mem x ∧ ¬ S.mem x := by
  apply Classical.byContradiction
  intro hn
  have eq : S = T := ext fun x => ⟨fun hx => h.1 hx,fun hx => by
    apply Classical.byContradiction
    intro no
    exact hn ⟨x,hx,no⟩⟩
  rw [eq] at h
  have := index_unique h (index_refl T)
  have := hp.1
  omega

theorem step_pivot (hp : Prime p) (h : Step S T) {x : Vec I} (hx : T.mem x)
    (out : ¬ S.mem x) : adjoin S x = T :=
  equal_index (adjoin_step hp out) h (adjoin_le h.1 hx)

end Cosets
section Enumeration

variable {A B : Type}

private theorem flatten {xs : List A} {f : A → List B} {R : B → B → Prop}
    (inner : ∀ a ∈ xs, (f a).Pairwise R)
    (outer : xs.Pairwise (fun a b => ∀ x ∈ f a, ∀ y ∈ f b, R x y)) :
    (xs.flatMap f).Pairwise R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp outer
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨inner a (by simp),ih (fun x hx => inner _ (by simp [hx])) hs,?_⟩
    intro x hx y hy
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    exact h b hb _ hx _ hy

private theorem fixed_length {xs : List A} {f : A → List B}
    (size : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm,
      size _ (by simp),ih (fun x hx => size _ (by simp [hx]))]

/-- Multiplication of actual subgroup indices. -/
theorem index_mul (h : Index S T n) (k : Index T U m) : Index S U (m*n) := by
  obtain ⟨le,r,hr,er⟩ := h
  obtain ⟨lt,s,hs,es⟩ := k
  let f (x : Vec I) := r.map (plus x)
  refine ⟨fun _ h => lt (le h),s.flatMap f,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    exact U.add (hs.inside _ ha) (lt (hr.inside _ hb))
  · intro x hx
    obtain ⟨a,ha,dx⟩ := hs.cover x hx
    obtain ⟨b,hb,dy⟩ := hr.cover _ dx
    exact ⟨plus a b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,by
      rw [show diff x (plus a b) = diff (diff x a) b by
        funext i; simp only [diff,plus]; omega]
      exact dy⟩
  · apply flatten
    · intro a _
      apply List.pairwise_map.mpr
      exact hr.apart.imp (by
        intro x y h
        rw [show diff (plus a x) (plus a y) = diff x y by
          funext i; simp only [diff,plus]; omega]
        exact h)
    · apply hs.apart.imp
      intro a b h x hx y hy d
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      apply h
      rw [← show diff (diff (plus a c) (plus b z)) (diff c z) = diff a b by
        funext i; simp only [diff,plus]; omega]
      exact T.sub (le d) (T.sub (hr.inside _ hc) (hr.inside _ hz))
  · rw [← es,fixed_length (n:=n) (fun _ _ => by simp [f,er])]

theorem path_index {xs : List (Intermediate p I)} (h : Path S xs) :
    Index S (top p I) (p^xs.length) := by
  induction xs generalizing S with
  | nil =>
    simp only [Path] at h
    rw [h,List.length_nil,Nat.pow_zero]
    exact index_refl _
  | cons T ts ih =>
    rw [Path] at h
    rw [List.length_cons,Nat.pow_succ]
    exact index_mul h.1 (ih h.2)

/-- Finite cardinality by exhaustive duplicate-free enumeration. -/
def Count (P : A → Prop) (n : Nat) : Prop :=
  ∃ r : List A, r.Nodup ∧ (∀ x, x ∈ r ↔ P x) ∧ r.length = n

theorem Count.single (a : A) : Count (fun x => x = a) 1 :=
  ⟨[a],by simp,fun _ => List.mem_singleton,rfl⟩

theorem Count.congr {P Q : A → Prop} (h : Count P n) (e : ∀ x, P x ↔ Q x) : Count Q n := by
  obtain ⟨r,nd,c,l⟩ := h
  exact ⟨r,nd,fun x => (c x).trans (e x),l⟩

theorem Count.fibers {P : A → Prop} {Q : A → B → Prop} (h : Count P n)
    (fib : ∀ x, P x → Count (Q x) m)
    (uniq : ∀ x y, P x → P y → ∀ b, Q x b → Q y b → x = y) :
    Count (fun b => ∃ a, P a ∧ Q a b) (n*m) := by
  classical
  obtain ⟨r,nd,c,l⟩ := h
  let f (x : A) := if h : P x then (fib x h).choose else []
  have hf (x : A) (hx : P x) :
      (f x).Nodup ∧ (∀ y, y ∈ f x ↔ Q x y) ∧ (f x).length = m := by
    unfold f
    simp only [hx, ↓reduceDIte]
    exact (fib x hx).choose_spec
  refine ⟨r.flatMap f,flatten (fun a ha => (hf a ((c _).mp ha)).1) ?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne u hu v hv e
    subst v
    have px := (c _).mp hx
    have py := (c _).mp hy
    exact ne (uniq x y px py _ (((hf x px).2.1 u).mp hu) (((hf y py).2.1 u).mp hv))
  · intro b
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hb⟩
      have px := (c _).mp hx
      exact ⟨x,px,((hf x px).2.1 _).mp hb⟩
    · rintro ⟨x,hx,hb⟩
      exact ⟨x,(c _).mpr hx,((hf x hx).2.1 _).mpr hb⟩
  · rw [← l, fixed_length (fun x hx => (hf _ ((c _).mp hx)).2.2)]

end Enumeration
section Projection

abbrev Mixed (p : Nat) (I J : Type) := Intermediate p (Sum I J)

variable {W W' : Mixed p I J}

def pair (x : Vec I) (y : Vec J) : Vec (Sum I J) := Sum.elim x y

theorem pair_lin (x z : Vec I) (y w : Vec J) (k : Int) :
    lin (pair x y) k (pair z w) = pair (lin x k z) (lin y k w) := by
  funext i; cases i <;> rfl

theorem decompose (z : Vec (Sum I J)) : ∃ a b, z = pair a b :=
  ⟨fun i => z (.inl i),fun j => z (.inr j),by funext i; cases i <;> rfl⟩

/-- Intersection with the old first piece. -/
def first (W : Mixed p I J) : Intermediate p I where
  mem x := W.mem (pair x origin)
  closed := by
    intro x y hx hy k
    have := W.closed hx hy k
    rw [pair_lin,show lin (origin : Vec J) k origin = origin by
      funext i; simp [lin,origin]] at this
    exact this
  multiples x := by
    rw [show pair (mul p x) (origin : Vec J) = mul p (pair x origin) by
      funext i; cases i <;> simp [mul,pair,origin]]
    exact W.multiples _

/-- Projection modulo the first piece. Lifts can be skew. -/
def second (W : Mixed p I J) : Intermediate p J where
  mem y := ∃ x, W.mem (pair x y)
  closed := by
    rintro y w ⟨x,hx⟩ ⟨z,hz⟩ k
    exact ⟨lin x k z,by rw [← pair_lin]; exact W.closed hx hz k⟩
  multiples y := by
    refine ⟨mul p origin,?_⟩
    rw [show pair (mul p (origin : Vec I)) (mul p y) = mul p (pair origin y) by
      funext i; cases i <;> rfl]
    exact W.multiples _

theorem first_residue [NeZero p] (W : Mixed p I J) (a : Residual p I) :
    (image (first W)).mem a ↔ (image W).mem (Sum.elim a (fun _ => 0)) := by
  rw [← reduce_lift a, reduce_mem]
  have z : reduce p (pair (lift a) (origin : Vec J)) =
      Sum.elim (reduce p (lift a)) (fun _ => 0) := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact rem_rep (0 : Fin p)
  rw [← z,reduce_mem]
  rfl

theorem second_residue [NeZero p] (W : Mixed p I J) (b : Residual p J) :
    (image (second W)).mem b ↔ ∃ a, (image W).mem (Sum.elim a b) := by
  constructor
  · rintro ⟨y,⟨x,hx⟩,rfl⟩
    exact ⟨reduce p x,pair x y,hx,by funext i; cases i <;> rfl⟩
  · rintro ⟨a,z,hz,e⟩
    obtain ⟨x,y,rfl⟩ := decompose z
    exact ⟨y,⟨x,hz⟩,funext fun j => congrFun e (.inr j)⟩

@[simp] theorem first_bottom : first (bottom p (Sum I J)) = bottom p I := by
  apply ext
  intro x
  constructor
  · rintro ⟨z,e⟩
    exact ⟨fun i => z (.inl i),funext fun i => congrFun e (.inl i)⟩
  · rintro ⟨x,rfl⟩
    exact (first _).multiples x

@[simp] theorem second_bottom : second (bottom p (Sum I J)) = bottom p J := by
  apply ext
  intro y
  constructor
  · rintro ⟨_,z,e⟩
    exact ⟨fun j => z (.inr j),funext fun j => congrFun e (.inr j)⟩
  · rintro ⟨y,rfl⟩
    exact (second _).multiples y

theorem eq_top_iff (W : Mixed p I J) :
    W = top p _ ↔ first W = top p I ∧ second W = top p J := by
  constructor
  · intro h
    rw [h]
    exact ⟨ext fun _ => Iff.rfl,ext fun _ => ⟨fun _ => trivial,fun _ => ⟨origin,trivial⟩⟩⟩
  · rintro ⟨ha,hb⟩
    apply ext
    intro z
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨x,y,rfl⟩ := decompose z
    obtain ⟨a,wa⟩ : (second W).mem y := by rw [hb]; trivial
    have wx : (first W).mem (diff x a) := by rw [ha]; trivial
    rw [← show plus (pair (diff x a) origin) (pair a y) = pair x y by
      funext i; cases i <;> simp [pair,plus,diff,origin]]
    exact W.add wx wa

theorem first_extension (W : Mixed p I J) (x : Vec I) :
    first (adjoin W (pair x origin)) = adjoin (first W) x ∧
    second (adjoin W (pair x origin)) = second W := by
  have z (k : Int) : lin (origin : Vec J) k origin = origin :=
    by funext i; simp [lin,origin]
  constructor
  · apply ext
    intro a
    change (∃ k, W.mem (lin (pair a origin) k (pair x origin))) ↔
      ∃ k, W.mem (pair (lin a k x) origin)
    simp only [pair_lin,z]
  · apply ext
    intro b
    constructor
    · rintro ⟨a,k,h⟩
      rw [pair_lin,show lin b k origin = b by funext i; simp [lin,origin]] at h
      exact ⟨_,h⟩
    · rintro ⟨a,h⟩
      exact ⟨a,incl_adjoin _ _ h⟩

theorem second_extension (hp : Prime p) (x : Vec I) {y : Vec J}
    (hy : ¬ (second W).mem y) :
    first (adjoin W (pair x y)) = first W ∧
    second (adjoin W (pair x y)) = adjoin (second W) y := by
  constructor
  · apply ext
    intro a
    refine ⟨?_,fun h => incl_adjoin _ _ h⟩
    rintro ⟨k,h⟩
    have hk : (second W).mem (mul (-k) y) := by
      rw [pair_lin,show lin origin k y = mul (-k) y by
        funext i; simp only [lin,mul,origin]; grind] at h
      exact ⟨_,h⟩
    obtain ⟨c,hc⟩ := (cancel hp hy _).mp hk
    have h' := W.multiples (mul c (pair x y))
    rw [show mul p (mul c (pair x y)) = mul (-k) (pair x y) by
      funext i; simp only [mul, hc,Int.mul_assoc]] at h'
    change W.mem (pair a origin)
    rw [← show diff (lin (pair a origin) k (pair x y)) (mul (-k) (pair x y)) =
        pair a origin by funext i; simp only [lin,mul,diff]; grind]
    exact W.sub h h'
  · apply ext
    intro b
    constructor
    · rintro ⟨a,k,h⟩
      rw [pair_lin] at h
      exact ⟨k,_,h⟩
    · rintro ⟨k,a,h⟩
      exact ⟨lin a (-k) x,k,by
        rw [pair_lin,show lin (lin a (-k) x) k x = a by
          funext i; simp only [lin]; grind]
        exact h⟩

/-- Each ambient step changes exactly one induced grade. -/
theorem step_split (hp : Prime p) (h : Step W W') :
    (Step (first W) (first W') ∧ second W' = second W) ∨
    (first W' = first W ∧ Step (second W) (second W')) := by
  obtain ⟨z,hz,out⟩ := outside hp h
  obtain ⟨x,y,rfl⟩ := decompose z
  by_cases hy : (second W).mem y
  · obtain ⟨a,ha⟩ := hy
    have hit : W'.mem (pair (diff x a) origin) := by
      rw [← show diff (pair x y) (pair a y) = pair (diff x a) origin by
        funext i; cases i <;> simp [pair,diff,origin]]
      exact W'.sub hz (h.1 ha)
    have miss : ¬ (first W).mem (diff x a) := by
      intro hx
      apply out
      rw [← show plus (pair (diff x a) origin) (pair a y) = pair x y by
        funext i; cases i <;> simp [pair,plus,diff,origin]]
      exact W.add hx ha
    rw [← step_pivot hp h hit miss,(first_extension _ _).1,(first_extension _ _).2]
    exact Or.inl ⟨adjoin_step hp miss,rfl⟩
  · rw [← step_pivot hp h hz (fun h => hy ⟨_,h⟩),
      (second_extension hp _ hy).1,(second_extension hp _ hy).2]
    exact Or.inr ⟨rfl,adjoin_step hp hy⟩
def Next (W : Mixed p I J) (A : Intermediate p I) (B : Intermediate p J)
    (Z : Mixed p I J) : Prop :=
  Step W Z ∧ first Z = A ∧ second Z = B

theorem first_lifts (hp : Prime p) {A : Intermediate p I} (h : Step (first W) A) :
    Count (Next W A (second W)) 1 := by
  obtain ⟨x,hx,miss⟩ := outside hp h
  apply (Count.single (adjoin W (pair x origin))).congr
  intro Z
  constructor
  · intro e
    rw [e]
    obtain ⟨e₁,e₂⟩ := first_extension W x
    exact ⟨adjoin_step hp miss,e₁.trans (step_pivot hp h hx miss),e₂⟩
  · rintro ⟨s,e,_⟩
    have hz : (first Z).mem x := e.symm ▸ hx
    exact (step_pivot hp s hz miss).symm

theorem second_lifts (hp : Prime p) {B : Intermediate p J}
    (h : Step (second W) B) (idx : Index (first W) (top p I) n) :
    Count (Next W (first W) B) n := by
  obtain ⟨y,hy,miss⟩ := outside hp h
  obtain ⟨_,r,hr,l⟩ := idx
  let f (a : Vec I) := adjoin W (pair a y)
  have out (a : Vec I) : ¬ W.mem (pair a y) := fun h => miss ⟨_,h⟩
  have fst (a : Vec I) : first (f a) = first W := (second_extension hp a miss).1
  refine ⟨r.map f,List.pairwise_map.mpr ?_,?_,by rw [List.length_map,l]⟩
  · apply hr.apart.imp
    intro a b ne e
    apply ne
    rw [← fst a]
    change (f a).mem (pair (diff a b) origin)
    rw [← show diff (pair a y) (pair b y) = pair (diff a b) origin by
      funext i; cases i <;> simp [pair,diff,origin]]
    have h₁ : (f a).mem (pair b y) := by rw [e]; exact mem_adjoin _ _
    exact (f a).sub (mem_adjoin _ _) h₁
  · intro Z
    constructor
    · intro hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨adjoin_step hp (out a),fst a,
        (second_extension hp a miss).2.trans (step_pivot hp h hy miss)⟩
    · rintro ⟨s,e₁,e₂⟩
      obtain ⟨a,ha⟩ : (second Z).mem y := e₂.symm ▸ hy
      obtain ⟨b,hb,d⟩ := hr.cover a trivial
      have hit : Z.mem (pair b y) := by
        rw [← show diff (pair a y) (pair (diff a b) origin) = pair b y by
          funext i; cases i <;> simp [pair,diff,origin] <;> omega]
        exact Z.sub ha (s.1 d)
      exact List.mem_map.mpr ⟨b,hb,step_pivot hp s hit (out b)⟩

end Projection
section Shuffles

variable {W : Mixed p I J}
  {as : List (Intermediate p I)} {bs : List (Intermediate p J)}
  {w : List Bool} {zs : List (Mixed p I J)}

def Shuffle (n m : Nat) (w : List Bool) := w.count true = n ∧ w.count false = m

/-- Count a B-insertion against every later A-insertion. On reversing
the path these are precisely A-deletions followed by B-deletions. -/
def cross : List Bool → Nat
  | [] => 0
  | true :: w => cross w
  | false :: w => w.count true + cross w

/-- Actual section and image at every step, in ascending order.
True marks an insertion on the first piece. -/
def Follows : Mixed p I J → List (Intermediate p I) → List (Intermediate p J) →
    List Bool → List (Mixed p I J) → Prop
  | _, [], [], [], [] => True
  | W, A :: as, bs, true :: w, Z :: zs =>
      Next W A (second W) Z ∧ Follows Z as bs w zs
  | W, as, B :: bs, false :: w, Z :: zs =>
      Next W (first W) B Z ∧ Follows Z as bs w zs
  | _, _, _, _, _ => False

theorem projected_paths (hp : Prime p) (h : Path W zs) :
    ∃ as bs w, Path (first W) as ∧ Path (second W) bs ∧
      Shuffle as.length bs.length w ∧ Follows W as bs w zs := by
  induction zs generalizing W with
  | nil =>
    rw [Path,eq_top_iff] at h
    exact ⟨[],[],[],h.1,h.2,by simp [Shuffle],by simp [Follows]⟩
  | cons Z zs ih =>
    rw [Path] at h
    obtain ⟨as,bs,w,ha,hb,hw,f⟩ := ih h.2
    rcases step_split hp h.1 with ⟨da,e⟩ | ⟨e,db⟩
    · rw [e] at hb
      exact ⟨first Z :: as,bs,true :: w,⟨da,ha⟩,hb,
        by simp [Shuffle,hw.1,hw.2],⟨⟨h.1,rfl,e⟩,f⟩⟩
    · rw [e] at ha
      exact ⟨as,second Z :: bs,false :: w,ha,⟨db,hb⟩,
        by simp [Shuffle,hw.1,hw.2],by rw [Follows]; exact ⟨⟨h.1,e,rfl⟩,f⟩⟩

theorem follows_path (ha : Path (first W) as) (hb : Path (second W) bs)
    (h : Follows W as bs w zs) : Path W zs := by
  induction zs generalizing W as bs w with
  | nil =>
    cases as <;> cases bs <;> cases w <;> simp only [Follows] at h
    all_goals try contradiction
    exact (eq_top_iff _).mpr ⟨ha,hb⟩
  | cons Z zs ih =>
    cases w with
    | nil => cases as <;> cases bs <;> simp [Follows] at h
    | cons c w =>
      cases c
      · cases bs with
        | nil => cases as <;> simp [Follows] at h
        | cons B bs =>
          rw [Follows] at h
          rw [Path] at hb
          exact ⟨h.1.1,ih (by rw [h.1.2.1]; exact ha)
            (by rw [h.1.2.2]; exact hb.2) h.2⟩
      · cases as with
        | nil => cases bs <;> simp [Follows] at h
        | cons A as =>
          rw [Follows] at h
          rw [Path] at ha
          exact ⟨h.1.1,ih (by rw [h.1.2.1]; exact ha.2)
            (by rw [h.1.2.2]; exact hb) h.2⟩

theorem step_ne (hp : Prime p) (h : Step S T) : T ≠ S := by
  obtain ⟨x,hx,o⟩ := outside hp h
  exact fun e => o (e ▸ hx)

theorem follows_unique (hp : Prime p) (ha : Path (first W) as) (hb : Path (second W) bs)
    (h : Follows W as bs w zs) {as' bs' w'} (h' : Follows W as' bs' w' zs) :
    as = as' ∧ bs = bs' ∧ w = w' := by
  induction zs generalizing W as bs w as' bs' w' with
  | nil =>
    cases w <;> cases as <;> cases bs <;> simp [Follows] at h
    cases w' <;> cases as' <;> cases bs' <;> simp_all [Follows]
  | cons Z zs ih =>
    cases w with
    | nil => cases as <;> cases bs <;> simp [Follows] at h
    | cons c w =>
      cases w' with
      | nil => cases as' <;> cases bs' <;> simp [Follows] at h'
      | cons c' w' =>
        cases c
        · cases bs with
          | nil => cases as <;> simp [Follows] at h
          | cons B bs =>
            rw [Follows] at h
            rw [Path] at hb
            cases c'
            · cases bs' with
              | nil => cases as' <;> simp [Follows] at h'
              | cons B' bs' =>
                rw [Follows] at h'
                have e := ih (by rw [h.1.2.1]; exact ha)
                  (by rw [h.1.2.2]; exact hb.2) h.2 h'.2
                exact ⟨e.1,by rw [← h.1.2.2,← h'.1.2.2,e.2.1],by rw [e.2.2]⟩
            · cases as' with
              | nil => cases bs' <;> simp [Follows] at h'
              | cons A' as' =>
                rw [Follows] at h'
                exact False.elim (step_ne hp hb.1 (h.1.2.2.symm.trans h'.1.2.2))
        · cases as with
          | nil => cases bs <;> simp [Follows] at h
          | cons A as =>
            rw [Follows] at h
            rw [Path] at ha
            cases c'
            · cases bs' with
              | nil => cases as' <;> simp [Follows] at h'
              | cons B' bs' =>
                rw [Follows] at h'
                exact False.elim (step_ne hp ha.1 (h.1.2.1.symm.trans h'.1.2.1))
            · cases as' with
              | nil => cases bs' <;> simp [Follows] at h'
              | cons A' as' =>
                rw [Follows] at h'
                have e := ih (by rw [h.1.2.1]; exact ha.2)
                  (by rw [h.1.2.2]; exact hb) h.2 h'.2
                exact ⟨by rw [← h.1.2.1,← h'.1.2.1,e.1],e.2.1,by rw [e.2.2]⟩
private theorem cons_count {A : Type} {P : A → Prop} {Q : A → List A → Prop}
    (h : Count P n) (k : ∀ a, P a → Count (Q a) m) :
    Count (fun xs => match xs with | [] => False | x :: xs => P x ∧ Q x xs) (n*m) := by
  let R (x : A) (ys : List A) := ∃ xs, Q x xs ∧ ys = x :: xs
  have f (x : A) (hx : P x) : Count (R x) m := by
    obtain ⟨r,nd,c,l⟩ := k x hx
    refine ⟨r.map (List.cons x),List.pairwise_map.mpr ?_,?_,by rw [List.length_map,l]⟩
    · exact List.Pairwise.imp (fun ne e => ne (List.cons.inj e).2) nd
    · intro ys
      rw [List.mem_map]
      exact ⟨fun ⟨xs,hx,e⟩ => ⟨xs,(c xs).mp hx,e.symm⟩,
        fun ⟨xs,hx,e⟩ => ⟨xs,(c xs).mpr hx,e.symm⟩⟩
  apply (h.fibers f (by
    rintro a b _ _ _ ⟨xs,_,rfl⟩ ⟨ys,_,e⟩
    exact (List.cons.inj e).1)).congr
  intro ys
  cases ys <;> simp [R]

/-- Number of ambient histories for any two prescribed internal
histories and a prescribed shuffle, starting even inside the interval.
The count is over lists of actual intermediate lattices. -/
theorem shuffle_multiplicity (hp : Prime p) (ha : Path (first W) as)
    (hb : Path (second W) bs) (hw : Shuffle as.length bs.length w) :
    Count (Follows W as bs w) (p ^ cross w) := by
  induction w generalizing W as bs with
  | nil =>
    simp [Shuffle] at hw
    have ea := List.length_eq_zero_iff.mp hw.1.symm
    have eb := List.length_eq_zero_iff.mp hw.2.symm
    subst as bs
    rw [cross,Nat.pow_zero]
    apply (Count.single []).congr
    intro zs
    cases zs <;> simp [Follows]
  | cons c w ih =>
    cases c
    · cases bs with
      | nil => simp [Shuffle] at hw
      | cons B bs =>
        simp [Shuffle] at hw
        rw [Path] at hb
        have k (Z : Mixed p I J) (e : Next W (first W) B Z) :
            Count (Follows Z as bs w) (p^cross w) :=
          ih (by rw [e.2.1]; exact ha) (by rw [e.2.2]; exact hb.2) hw
        rw [cross,Nat.pow_add,hw.1]
        apply (cons_count (second_lifts hp hb.1 (path_index ha)) k).congr
        intro zs
        cases zs <;> simp [Follows]
    · cases as with
      | nil => simp [Shuffle] at hw
      | cons A as =>
        simp [Shuffle] at hw
        rw [Path] at ha
        have k (Z : Mixed p I J) (e : Next W A (second W) Z) :
            Count (Follows Z as bs w) (p^cross w) :=
          ih (by rw [e.2.1]; exact ha.2) (by rw [e.2.2]; exact hb) hw
        rw [cross,← Nat.one_mul (p^cross w)]
        apply (cons_count (first_lifts hp ha.1) k).congr
        intro zs
        cases zs <;> simp [Follows]

end Shuffles
section Normalization

variable {X : Type}

theorem Count.empty (X : Type) : Count (fun _ : X => False) 0 :=
  ⟨[],by simp,by simp,rfl⟩

theorem Count.disjoint {P Q : X → Prop} (h : Count P n) (k : Count Q m)
    (disj : ∀ x, P x → Q x → False) : Count (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨r,dr,cr,lr⟩ := h
  obtain ⟨s,ds,cs,ls⟩ := k
  refine ⟨r++s,List.nodup_append.mpr ⟨dr,ds,?_⟩,fun x => by
    rw [List.mem_append,cr,cs],by rw [List.length_append,lr,ls]⟩
  rintro a ha _ hb rfl
  exact disj a ((cr _).mp ha) ((cs _).mp hb)

/-- Evaluate the sum of word weights by the two possible first
insertions. In the B branch all n A-insertions are still to come. -/
def gauss (p : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, m+1 => gauss p n (m+1) + p^(n+1) * gauss p (n+1) m

def qInt (p n : Nat) : Nat := (p^n-1)/(p-1)

def flags (p : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => flags p n * qInt p (n+1)

theorem qInt_spec (hp : Prime p) (n : Nat) : qInt p n * (p-1) + 1 = p^n := by
  have hp0 := hp.1
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    have e : (qInt p n * p + 1) * (p-1) + 1 = p^(n+1) := by
      rw [Nat.pow_succ,← ih,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (qInt p n) p,
        Nat.add_mul,Nat.one_mul]
      omega
    have d : qInt p (n+1) = qInt p n * p + 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul _ 1, Nat.one_mul]; omega)
    rw [d,e]

theorem qInt_add (hp : Prime p) (n m : Nat) :
    qInt p (n+m) = qInt p n + p^n * qInt p m := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by have := hp.1; omega)
  suffices qInt p (n+m) * (p-1) + 1 = (qInt p n + p^n * qInt p m) * (p-1) + 1 by omega
  rw [qInt_spec hp,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,
    Nat.add_right_comm, qInt_spec hp]
  conv => rhs; lhs; rw [← Nat.mul_one (p^n)]
  rw [← Nat.mul_add,Nat.add_comm 1,qInt_spec hp]

theorem flags_succ (p n : Nat) : flags p (n+1) = flags p n * qInt p (n+1) := rfl

theorem gaussian_normalization (hp : Prime p) (n m : Nat) :
    gauss p n m * (flags p n * flags p m) = flags p (n+m) := by
  induction n generalizing m with
  | zero => simp [gauss,flags]
  | succ n ih =>
    induction m with
    | zero => simp [gauss,flags]
    | succ m im =>
      have a := ih (m+1)
      have b := im
      rw [show (n+1)+m = n+(m+1) by omega] at b
      rw [gauss,show n+1+(m+1) = n+(m+1)+1 by omega,flags_succ p (n+(m+1)),
        show n+(m+1)+1 = (n+1)+(m+1) by omega,qInt_add hp (n+1) (m+1)]
      rw [flags_succ p m] at a
      rw [flags_succ p n] at b
      rw [flags_succ p m,flags_succ p n]
      grind

end Normalization
section Product

variable {W : Mixed p I J}
  {as : List (Intermediate p I)} {bs : List (Intermediate p J)}

def WithPair (W : Mixed p I J) (as : List (Intermediate p I)) (bs : List (Intermediate p J))
    (zs : List (Mixed p I J)) : Prop :=
  ∃ w, Shuffle as.length bs.length w ∧ Follows W as bs w zs

def Starts (c : Bool) (W : Mixed p I J) (as : List (Intermediate p I))
    (bs : List (Intermediate p J)) (zs : List (Mixed p I J)) : Prop :=
  ∃ w, Shuffle as.length bs.length (c::w) ∧ Follows W as bs (c::w) zs

private theorem starts_first (hp : Prime p) {A : Intermediate p I}
    (h : Step (first W) A)
    (ih : ∀ Z, Next W A (second W) Z → Count (WithPair Z as bs) n) :
    Count (Starts true W (A::as) bs) n := by
  have c := cons_count (first_lifts hp h) ih
  rw [Nat.one_mul] at c
  apply c.congr
  intro zs
  cases zs with
  | nil => simp [Starts,Follows]
  | cons Z zs =>
    simp only [Starts,Follows,WithPair,Shuffle,List.length_cons]
    constructor
    · rintro ⟨step,w,⟨a,b⟩,lift⟩
      exact ⟨w,by simp [a,b],step,lift⟩
    · rintro ⟨w,s,step,lift⟩
      exact ⟨step,w,by simpa using s,lift⟩

private theorem starts_second (hp : Prime p) {B : Intermediate p J}
    (h : Step (second W) B) (ha : Path (first W) as)
    (ih : ∀ Z, Next W (first W) B Z → Count (WithPair Z as bs) n) :
    Count (Starts false W as (B::bs)) (p^as.length*n) := by
  apply (cons_count (second_lifts hp h (path_index ha)) ih).congr
  intro zs
  cases zs with
  | nil => simp [Starts,Follows]
  | cons Z zs =>
    simp only [Starts,Follows,WithPair,Shuffle,List.length_cons]
    constructor
    · rintro ⟨step,w,⟨a,b⟩,lift⟩
      exact ⟨w,by simp [a,b],step,lift⟩
    · rintro ⟨w,s,step,lift⟩
      exact ⟨step,w,by simpa using s,lift⟩

/-- Summing over the disjoint two-way shuffles for a fixed pair of
internal paths gives the Gaussian binomial. -/
theorem pair_multiplicity (hp : Prime p) (ha : Path (first W) as)
    (hb : Path (second W) bs) :
    Count (WithPair W as bs) (gauss p as.length bs.length) := by
  induction as generalizing W bs with
  | nil =>
    induction bs generalizing W with
    | nil =>
      simp only [List.length_nil,gauss]
      apply (Count.single []).congr
      intro zs
      constructor
      · rintro rfl
        exact ⟨[],by simp [Shuffle],by simp [Follows]⟩
      · rintro ⟨w,_,h⟩
        cases w <;> cases zs <;> simp_all [Follows]
    | cons B bs ih =>
      rw [Path] at hb
      have c := starts_second (as:=[]) (bs:=bs) hp hb.1 ha
        (fun Z e => ih (by rw [e.2.1]; exact ha) (by rw [e.2.2]; exact hb.2))
      simp only [List.length_nil,Nat.pow_zero,Nat.one_mul,gauss] at c
      simp only [List.length_nil,List.length_cons,gauss]
      apply c.congr
      intro zs
      constructor
      · rintro ⟨w,h,f⟩
        exact ⟨false::w,h,f⟩
      · rintro ⟨w,h,f⟩
        cases w with
        | nil => simp [Shuffle] at h
        | cons d w =>
          cases d
          · exact ⟨w,h,f⟩
          · simp [Shuffle] at h
  | cons A as ia =>
    induction bs generalizing W with
    | nil =>
      rw [Path] at ha
      have c := starts_first (as:=as) (bs:=[]) hp ha.1
        (fun Z e => ia (by rw [e.2.1]; exact ha.2) (by rw [e.2.2]; exact hb))
      simp only [List.length_nil,show ∀ n, gauss p n 0 = 1 by
        intro n; cases n <;> simp [gauss]] at c
      simp only [List.length_nil,List.length_cons,gauss]
      apply c.congr
      intro zs
      constructor
      · rintro ⟨w,h,f⟩
        exact ⟨true::w,h,f⟩
      · rintro ⟨w,h,f⟩
        cases w with
        | nil => simp [Shuffle] at h
        | cons d w =>
          cases d
          · simp [Shuffle] at h
          · exact ⟨w,h,f⟩
    | cons B bs ib =>
      have ha' := ha
      have hb' := hb
      rw [Path] at ha' hb'
      have ca := starts_first (as:=as) (bs:=B::bs) hp (ha'.1)
        (fun Z e => ia (by rw [e.2.1]; exact ha'.2)
          (by rw [e.2.2]; exact hb))
      have cb := starts_second (as:=A::as) (bs:=bs) hp (hb'.1) ha
        (fun Z e => ib (by rw [e.2.1]; exact ha)
          (by rw [e.2.2]; exact hb'.2))
      have disj : ∀ zs, Starts true W (A::as) (B::bs) zs →
          Starts false W (A::as) (B::bs) zs → False := by
        rintro zs ⟨_,_,u⟩ ⟨_,_,v⟩
        exact Bool.noConfusion (List.cons.inj (follows_unique hp ha hb u v).2.2).1
      rw [List.length_cons,List.length_cons,gauss]
      apply (ca.disjoint cb disj).congr
      intro zs
      constructor
      · rintro (⟨w,h,f⟩|⟨w,h,f⟩)
        · exact ⟨true::w,h,f⟩
        · exact ⟨false::w,h,f⟩
      · rintro ⟨w,h,f⟩
        cases w with
        | nil => simp [Shuffle] at h
        | cons d w =>
          cases d
          · exact Or.inr ⟨w,h,f⟩
          · exact Or.inl ⟨w,h,f⟩

end Product
section Independence

abbrev History (p : Nat) (I : Type) := List (Intermediate p I)
abbrev Valid (p : Nat) (I : Type) := Path (bottom p I)

/-- An event of k histories of length n. -/
structure Event (p : Nat) (I : Type) (n k : Nat) (P : History p I → Prop) : Prop where
  valid : ∀ a, P a → Valid p I a
  size : ∀ a, P a → a.length = n
  card : Count P k

variable {a b : Nat} {P : History p I → Prop} {Q : History p J → Prop}

def Join (P : History p I → Prop) (Q : History p J → Prop)
    (test : List Bool → Prop) (zs : History p (Sum I J)) : Prop :=
  ∃ xs ys w, P xs ∧ Q ys ∧ Shuffle xs.length ys.length w ∧
    test w ∧ Follows (bottom p _) xs ys w zs

private theorem join_count (hp : Prime p) (e : Event p I n a P) (f : Event p J m b Q)
    {test : List Bool → Prop} {k : Nat}
    (c : ∀ xs ys, P xs → Q ys →
      Count (fun zs => ∃ w, Shuffle xs.length ys.length w ∧ test w ∧
        Follows (bottom p _) xs ys w zs) k) :
    Count (Join P Q test) (a * (b*k)) := by
  let R (xs : History p I) (ys : History p J) (zs : History p (Sum I J)) :=
    ∃ w, Shuffle xs.length ys.length w ∧ test w ∧ Follows (bottom p _) xs ys w zs
  have ha (xs : History p I) (hx : P xs) :
      Path (first (bottom p (Sum I J))) xs := by rw [first_bottom]; exact e.valid _ hx
  have hb (ys : History p J) (hy : Q ys) :
      Path (second (bottom p (Sum I J))) ys := by rw [second_bottom]; exact f.valid _ hy
  have d (xs : History p I) (hx : P xs) :
      Count (fun zs => ∃ ys, Q ys ∧ R xs ys zs) (b*k) := by
    apply f.card.fibers (Q:=R xs) (fun ys hy => c _ _ hx hy)
    rintro ys ys' hy _ zs ⟨_,_,_,h⟩ ⟨_,_,_,h'⟩
    exact (follows_unique hp (ha _ hx) (hb _ hy) h h').2.1
  apply (e.card.fibers d (by
    rintro xs xs' hx _ zs ⟨ys,hy,_,_,_,h⟩ ⟨_,_,_,_,_,h'⟩
    exact (follows_unique hp (ha _ hx) (hb _ hy) h h').1)).congr
  intro zs
  exact ⟨fun ⟨xs,hx,ys,hy,w,r,t,l⟩ => ⟨xs,ys,w,hx,hy,r,t,l⟩,
    fun ⟨xs,ys,w,hx,hy,r,t,l⟩ => ⟨xs,hx,ys,hy,w,r,t,l⟩⟩

theorem follows_length {W : Mixed p I J} {xs ys w zs}
    (h : Follows W xs ys w zs) : zs.length = xs.length + ys.length := by
  induction zs generalizing W xs ys w with
  | nil =>
    cases w <;> cases xs <;> cases ys <;> simp_all [Follows]
  | cons Z zs ih =>
    cases w with
    | nil => cases xs <;> cases ys <;> simp [Follows] at h
    | cons c w =>
      cases c
      · cases ys with
        | nil => cases xs <;> simp [Follows] at h
        | cons B ys =>
          rw [Follows] at h
          rw [List.length_cons,List.length_cons,ih h.2]
          omega
      · cases xs with
        | nil => cases ys <;> simp [Follows] at h
        | cons A xs =>
          rw [Follows] at h
          rw [List.length_cons,List.length_cons,ih h.2]
          omega

private theorem join_event (e : Event p I n a P) (f : Event p J m b Q)
    {test : List Bool → Prop} {k : Nat} (c : Count (Join P Q test) k) :
    Event p (Sum I J) (n+m) k (Join P Q test) := by
  refine ⟨?_,?_,c⟩
  · rintro zs ⟨xs,ys,_,hx,hy,_,_,lift⟩
    exact follows_path (by rw [first_bottom]; exact e.valid _ hx)
      (by rw [second_bottom]; exact f.valid _ hy) lift
  · rintro zs ⟨xs,ys,_,hx,hy,_,_,lift⟩
    rw [follows_length lift,e.size _ hx,f.size _ hy]

/-- Joint mass for two arbitrary internal events and a specified
interleaving. In particular use singletons for a point probability. -/
theorem word_law (hp : Prime p) (e : Event p I n a P) (f : Event p J m b Q)
    {w : List Bool} (hw : Shuffle n m w) :
    Event p (Sum I J) (n+m) (a * (b * p^cross w)) (Join P Q (· = w)) := by
  apply join_event e f
  apply join_count hp e f
  intro xs ys hx hy
  have hw' : Shuffle xs.length ys.length w := by rw [e.size _ hx,f.size _ hy]; exact hw
  apply (shuffle_multiplicity (W:=bottom p (Sum I J)) hp
    (by rw [first_bottom]; exact e.valid _ hx) (by rw [second_bottom]; exact f.valid _ hy) hw').congr
  intro zs
  exact ⟨fun h => ⟨w,hw',rfl,h⟩,fun ⟨_,_,rfl,h⟩ => h⟩

/-- Product rule over all interleavings. Dividing by the total count
cancels the Gaussian factor, independently of the two events. -/
theorem independent (hp : Prime p) (e : Event p I n a P) (f : Event p J m b Q) :
    Event p (Sum I J) (n+m) (a * (b * gauss p n m)) (Join P Q (fun _ => True)) := by
  apply join_event e f
  apply join_count hp e f
  intro xs ys hx hy
  rw [← e.size _ hx,← f.size _ hy]
  apply (pair_multiplicity (W:=bottom p (Sum I J)) hp
    (by rw [first_bottom]; exact e.valid _ hx) (by rw [second_bottom]; exact f.valid _ hy)).congr
  intro zs
  simp [WithPair]

abbrev AllPaths (p : Nat) (I : Type) (n : Nat) :=
  Event p I n (flags p n) (Valid p I)

theorem all_split (hp : Prime p) :
    Join (Valid p I) (Valid p J) (fun _ => True) = Valid p (Sum I J) := by
  funext zs
  apply propext
  constructor
  · rintro ⟨xs,ys,w,hx,hy,hw,_,h⟩
    exact follows_path (by rw [first_bottom]; exact hx) (by rw [second_bottom]; exact hy) h
  · intro h
    obtain ⟨xs,ys,w,hx,hy,hw,f⟩ := projected_paths hp h
    rw [first_bottom] at hx
    rw [second_bottom] at hy
    exact ⟨xs,ys,w,hx,hy,hw,trivial,f⟩

theorem all_sum (hp : Prime p) (e : AllPaths p I n) (f : AllPaths p J m) :
    AllPaths p (Sum I J) (n+m) := by
  have h := independent hp e f
  rw [all_split hp,← Nat.mul_assoc,Nat.mul_comm,gaussian_normalization hp] at h
  exact h

end Independence
section Ranks

theorem only_nil (hp : Prime p) {xs : History p I} :
    Path (top p I) xs ↔ xs = [] := by
  cases xs with
  | nil => simp [Path]
  | cons T ts =>
    simp only [Path,List.cons_ne_nil,iff_false]
    rintro ⟨step,_⟩
    obtain ⟨x,_,miss⟩ := outside hp step
    exact miss trivial

theorem all_empty (hp : Prime p) : AllPaths p Empty 0 := by
  have e : bottom p Empty = top p Empty := by
    apply ext
    intro x
    exact ⟨fun _ => trivial,fun _ => ⟨origin,by funext i; cases i⟩⟩
  have h (xs : History p Empty) : Valid p Empty xs ↔ xs = [] := by
    rw [Valid,e,only_nil hp]
  exact ⟨fun _ hx => hx,fun xs hx => by rw [(h xs).mp hx]; rfl,
    (Count.single []).congr (fun xs => (h xs).symm)⟩

theorem line_step (hp : Prime p) : Step (bottom p Unit) (top p Unit) := by
  let e : Vec Unit := fun _ => 1
  have ne : ¬ (bottom p Unit).mem e := by
    rintro ⟨x,hx⟩
    have d : (p : Int) ∣ (1 : Int) := ⟨x (), congrFun hx ()⟩
    have lo := hp.1
    have := Int.emod_eq_zero_of_dvd d
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    contradiction
  have a : adjoin (bottom p Unit) e = top p Unit := by
    apply ext
    intro x
    refine ⟨fun _ => trivial,fun _ => ⟨x (),?_⟩⟩
    rw [show lin x (x ()) e = origin by funext i; cases i; simp [e,lin,origin]]
    exact (bottom p Unit).zero
  rw [← a]
  exact adjoin_step hp ne

theorem all_line (hp : Prime p) : AllPaths p Unit 1 := by
  have h (xs : History p Unit) : Valid p Unit xs ↔ xs = [top p Unit] := by
    cases xs with
    | nil =>
      exact ⟨fun e => False.elim (step_ne hp (line_step hp) (Eq.symm e)),
        fun h => False.elim (by contradiction)⟩
    | cons T ts =>
      rw [Valid,Path]
      constructor
      · rintro ⟨s,t⟩
        have e := equal_index s (line_step hp) (fun _ _ => trivial)
        rw [e] at t
        rw [e,(only_nil hp).mp t]
      · intro e
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨line_step hp,rfl⟩
  have q : qInt p 1 = 1 := by
    have lo := hp.1
    simp [qInt,Nat.div_self (show 0 < p-1 by omega)]
  refine ⟨fun _ hx => hx,fun xs hx => by rw [(h xs).mp hx]; rfl,?_⟩
  rw [flags_succ,flags,q,Nat.one_mul]
  exact (Count.single _).congr (fun xs => (h xs).symm)

/-- Recursively indexed integral coordinates, one copy of Unit per
basis vector. -/
def Coord : Nat → Type
  | 0 => Empty
  | n+1 => Sum Unit (Coord n)

theorem all_coordinates (hp : Prime p) (n : Nat) : AllPaths p (Coord n) n := by
  induction n with
  | zero => exact all_empty hp
  | succ n ih =>
    have h := all_sum hp (all_line hp) ih
    rw [Nat.add_comm] at h
    exact h

/-- Block coordinates in an integral basis fitted to the marked flag. -/
def Blocks : List Nat → Type
  | [] => Empty
  | n :: ns => Sum (Coord n) (Blocks ns)

theorem all_blocks (hp : Prime p) (ns : List Nat) : AllPaths p (Blocks ns) ns.sum := by
  induction ns with
  | nil => exact all_empty hp
  | cons n ns ih => exact all_sum hp (all_coordinates hp n) ih

theorem flags_positive (hp : Prime p) (n : Nat) : 0 < flags p n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [flags_succ]
    apply Nat.mul_pos ih
    have h := qInt_spec hp (n+1)
    have h' := Nat.pow_lt_pow_right hp.1 (show 0 < n+1 by omega)
    rw [Nat.pow_zero] at h'
    cases eq : qInt p (n+1) with
    | zero => rw [eq,Nat.zero_mul] at h; omega
    | succ => omega

end Ranks
section Many

def bits (w : List Nat) := w.map (fun k => k == 0)

def rest : List Nat → List Nat
  | [] => []
  | 0 :: w => rest w
  | (n+1) :: w => n :: rest w

/-- Block labels start at zero. This is the content check on an
insertion word, read in reverse for deletion. -/
def Schedule : List Nat → List Nat → Prop
  | [], w => w = []
  | n :: ns, w => Shuffle n ns.sum (bits w) ∧ Schedule ns (rest w)

/-- Number of increasing pairs in the reversed word. -/
def pairs : List Nat → Nat
  | [] => 0
  | k :: w => w.countP (fun i => i < k) + pairs w

private theorem lower_count (k : Nat) (w : List Nat) :
    w.countP (fun i => i < k+1) =
      (bits w).count true + (rest w).countP (fun i => i < k) := by
  induction w with
  | nil => simp [bits,rest]
  | cons x xs ih =>
    cases x <;> simp [bits,rest,List.countP_cons] at * <;> omega

theorem pairs_split (w : List Nat) : pairs w = cross (bits w) + pairs (rest w) := by
  induction w with
  | nil => simp [bits,rest,pairs,cross]
  | cons x xs ih =>
    cases x with
    | zero =>
      rw [pairs,ih,rest,show bits (0::xs) = true::bits xs by rfl,cross]
      have h : xs.countP (fun i => i < 0) = 0 := by
        simp [List.countP_eq_length_filter]
      omega
    | succ k =>
      rw [pairs,ih,rest,show bits ((k+1)::xs) = false::bits xs by rfl,cross,
        lower_count,pairs]
      omega

theorem schedule_length {ns w : List Nat} (h : Schedule ns w) : w.length = ns.sum := by
  induction ns generalizing w with
  | nil => rw [Schedule] at h; rw [h]; rfl
  | cons n ns _ =>
    rw [Schedule] at h
    have e (w : List Bool) : w.length = w.count true + w.count false := by
      induction w with
      | nil => simp
      | cons x xs ih => cases x <;> simp <;> omega
    have eq := e (bits w)
    rw [h.1.1,h.1.2] at eq
    simpa [bits] using eq

def internal (p : Nat) : List Nat → Nat
  | [] => 1
  | n::ns => flags p n * internal p ns

def multinomial (p : Nat) : List Nat → Nat
  | [] => 1
  | n::ns => gauss p n ns.sum * multinomial p ns

theorem multinomial_normalization (hp : Prime p) (ns : List Nat) :
    internal p ns * multinomial p ns = flags p ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [internal,multinomial,List.sum_cons,← gaussian_normalization hp n ns.sum,← ih]
    grind

theorem gaussian_quotient (hp : Prime p) (ns : List Nat) :
    multinomial p ns = flags p ns.sum / internal p ns := by
  have pos : 0 < internal p ns := by
    induction ns with
    | nil => exact Nat.zero_lt_one
    | cons n ns ih => exact Nat.mul_pos (flags_positive hp n) ih
  rw [← multinomial_normalization hp ns,Nat.mul_div_cancel_left _ pos]

/-- A tuple of arbitrary events, one predicate on the entire internal
history of each block. This describes sets, with no law on them. -/
inductive Selection (p : Nat) : List Nat → Type where
  | nil : Selection p []
  | cons {n k : Nat} {ns : List Nat} {P : History p (Coord n) → Prop}
    (event : Event p (Coord n) n k P) (tail : Selection p ns) : Selection p (n::ns)

variable {ns : List Nat}

def selected : {ns : List Nat} → Selection p ns → Nat
  | _, .nil => 1
  | _, .cons (k:=k) _ t => k * selected t

def joint (w : List Nat) : {ns : List Nat} → Selection p ns → History p (Blocks ns) → Prop
  | _, .nil => Valid p Empty
  | _, .cons (P:=P) _ t => Join P (joint (rest w) t) (· = bits w)

def localEvents : {ns : List Nat} → Selection p ns → History p (Blocks ns) → Prop
  | _, .nil => Valid p Empty
  | _, .cons (P:=P) _ t => Join P (localEvents t) (fun _ => True)

/-- CCXXIX 5.1, the joint law in counts. For any tuple of internal
events, the number of ambient chains in these events with word w is
the product of the internal counts times the weight of w. -/
theorem joint_law (hp : Prime p) (s : Selection p ns) {w : List Nat} (hw : Schedule ns w) :
    Event p (Blocks ns) ns.sum (selected s * p^pairs w) (joint w s) := by
  induction s generalizing w with
  | nil =>
    rw [Schedule] at hw
    rw [hw,pairs,Nat.pow_zero,Nat.mul_one]
    exact all_empty hp
  | @cons n k ns P e t ih =>
    rw [Schedule] at hw
    have h := word_law hp e (ih hw.2) hw.1
    rw [List.sum_cons,selected,pairs_split,Nat.pow_add,joint]
    rw [show k * selected t * (p^cross (bits w) * p^pairs (rest w)) =
        k * (selected t * p^pairs (rest w) * p^cross (bits w)) by grind]
    exact h

/-- CCXXIX 5.1 and the counting part of 5.2. After removing the word
constraint the factor is the Gaussian multinomial. -/
theorem product_law (hp : Prime p) (s : Selection p ns) :
    Event p (Blocks ns) ns.sum (selected s * multinomial p ns) (localEvents s) := by
  induction s with
  | nil => exact all_empty hp
  | @cons n k ns P e t ih =>
    rw [List.sum_cons,selected,multinomial,localEvents]
    rw [show k * selected t * (gauss p n ns.sum * multinomial p ns) =
        k * (selected t * multinomial p ns * gauss p n ns.sum) by grind]
    exact independent hp e ih

end Many
section Realization

variable {ns : List Nat}

def unrestricted (hp : Prime p) : (ns : List Nat) → Selection p ns
  | [] => .nil
  | n::ns => .cons (all_coordinates hp n) (unrestricted hp ns)

theorem unrestricted_count (hp : Prime p) (ns : List Nat) :
    selected (unrestricted hp ns) = internal p ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [unrestricted,selected,ih,internal]

theorem unrestricted_valid (hp : Prime p) (ns : List Nat) :
    localEvents (unrestricted hp ns) = Valid p (Blocks ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [unrestricted,localEvents,ih,all_split hp]
    rfl

theorem word_count (hp : Prime p) {w : List Nat} (h : Schedule ns w) :
    Count (joint w (unrestricted hp ns)) (internal p ns * p^pairs w) := by
  rw [← unrestricted_count hp]
  exact (joint_law hp _ h).card

private theorem merge_exists {b : List Bool} {v : List Nat} (h : b.count false = v.length) :
    ∃ w, bits w = b ∧ rest w = v := by
  induction b generalizing v with
  | nil => simp at h; exact ⟨[],rfl,by rw [List.length_eq_zero_iff.mp h.symm]; rfl⟩
  | cons d b ih =>
    cases d
    · cases v with
      | nil => simp at h
      | cons x v =>
        simp at h
        obtain ⟨w,hw,hv⟩ := ih h
        exact ⟨(x+1)::w,by rw [show bits ((x+1)::w) = false::bits w by rfl,hw],
          by rw [rest,hv]⟩
    · simp at h
      obtain ⟨w,hw,hv⟩ := ih h
      exact ⟨0::w,by rw [show bits (0::w) = true::bits w by rfl,hw],hv⟩

private theorem merge_unique {u v : List Nat} (h : bits u = bits v)
    (e : rest u = rest v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [bits] at *
  | cons x u ih =>
    cases v with
    | nil => simp [bits] at h
    | cons y v =>
      cases x <;> cases y <;> simp [bits,rest] at *
      · exact ih h e
      · exact ⟨e.1, ih h e.2⟩

/-- Deleting the word constraint is exactly the union over admissible
words. This includes all chains when the internal events are unrestricted. -/
theorem word_coverage (hp : Prime p) (s : Selection p ns) (zs : History p (Blocks ns)) :
    localEvents s zs ↔ ∃ w, Schedule ns w ∧ joint w s zs := by
  induction s with
  | nil => exact ⟨fun h => ⟨[],rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
  | @cons n k ns P e t ih =>
    rw [localEvents]
    constructor
    · rintro ⟨xs,ys,b,hx,hy,hb,_,h⟩
      have ex := e.size xs hx
      have ey := (product_law hp t).size ys hy
      obtain ⟨v,hv,hv'⟩ := (ih ys).mp hy
      obtain ⟨w,hw,r⟩ := merge_exists (v:=v) (hb.2.trans (ey.trans (schedule_length hv).symm))
      refine ⟨w,by rw [Schedule,hw,r,← ex,← ey]; exact ⟨hb,hv⟩,?_⟩
      rw [joint,r]
      exact ⟨xs,ys,b,hx,hv',hb,hw.symm,h⟩
    · rintro ⟨w,hw,h⟩
      rw [Schedule] at hw
      rw [joint] at h
      obtain ⟨xs,ys,b,hx,hy,hb,_,f⟩ := h
      exact ⟨xs,ys,b,hx,(ih ys).mpr ⟨_,hw.2,hy⟩,hb,trivial,f⟩

theorem word_unique (hp : Prime p) (s : Selection p ns) (zs : History p (Blocks ns))
    {u v : List Nat} (hu : Schedule ns u) (hv : Schedule ns v)
    (a : joint u s zs) (b : joint v s zs) : u = v := by
  induction s generalizing u v with
  | nil => exact (show u = [] from hu).trans (show v = [] from hv).symm
  | @cons n k ns P e t ih =>
    rw [Schedule] at hu hv
    rw [joint] at a b
    obtain ⟨xs,ys,_,hx,hy,_,rfl,h⟩ := a
    obtain ⟨xs',ys',_,_,hy',_,rfl,h'⟩ := b
    have eq := follows_unique hp (by rw [first_bottom]; exact e.valid _ hx)
      (by rw [second_bottom]; exact (joint_law hp t hu.2).valid _ hy) h h'
    rw [← eq.2.1] at hy'
    exact merge_unique eq.2.2 (ih ys hu.2 hv.2 hy hy')

theorem Event.singleton {x : History p (Coord n)} (hp : Prime p)
    (h : Valid p (Coord n) x) :
    Event p (Coord n) n 1 (· = x) :=
  ⟨fun _ e => e.symm ▸ h,fun _ e => e.symm ▸ (all_coordinates hp n).size x h,Count.single _⟩

theorem Event.restrict (hp : Prime p) (test : History p (Coord n) → Prop) :
    ∃ k, Event p (Coord n) n k (fun x => Valid p (Coord n) x ∧ test x) := by
  classical
  have h := all_coordinates hp n
  obtain ⟨r,nd,c,l⟩ := h.card
  let s := r.filter (fun x => decide (test x))
  exact ⟨s.length,fun _ e => e.1,fun x e => h.size x e.1,
    s,nd.filter _,fun x => by simp [s,c],rfl⟩

end Realization
section Flags

variable [NeZero p] {ns : List Nat}

def flagImage (P : History p I → Prop) (ys : List (Space p I)) : Prop :=
  ∃ xs, P xs ∧ xs.map image = ys

theorem flag_count {P : History p I → Prop} (h : Count P n) :
    Count (flagImage P) n := by
  obtain ⟨r,nd,c,l⟩ := h
  refine ⟨r.map (List.map image),List.pairwise_map.mpr ?_,?_,by rw [List.length_map,l]⟩
  · apply List.Pairwise.imp _ nd
    intro x y ne e
    apply ne
    simpa [List.map_map,Function.comp_def] using congrArg (List.map preimage) e
  · intro ys
    rw [List.mem_map]
    simp only [c,flagImage]

theorem complete_flag_count (hp : Prime p) (ns : List Nat) :
    Count (FlagPath (trivialSpace p (Blocks ns))) (flags p ns.sum) := by
  apply (flag_count (all_blocks hp ns).card).congr
  intro ys
  constructor
  · rintro ⟨xs,h,rfl⟩
    rw [← image_bottom,path_image]
    exact h
  · intro h
    exact ⟨_,(toChain (I:=Blocks ns) ⟨ys,h⟩).property,
      congrArg Subtype.val (chain_flag_bijection.2 ⟨ys,h⟩)⟩

/-- Selection by a prescribed internal finite-field flag, transported
back to the original sample space. -/
theorem prescribed_flag (hp : Prime p) (ys : CompleteFlags p (Coord n)) :
    Event p (Coord n) n 1 (fun xs => xs.map image = ys.val) := by
  have eq : (fun xs : History p (Coord n) => xs.map image = ys.val) =
      (fun xs => xs = (toChain ys).val) := by
    funext xs
    exact propext ⟨fun h => by
        simpa [toChain,List.map_map,Function.comp_def] using congrArg (List.map preimage) h,
      fun h => by rw [h]; exact congrArg Subtype.val (chain_flag_bijection.2 ys)⟩
  rw [eq]
  exact Event.singleton hp (toChain ys).property

end Flags

section Recurrence

variable {p : Nat} {ns u v : List Nat}

abbrev State := Nat → Nat
def rankAt (ns : List Nat) (i : Nat) := ns[i]?.getD 0
def counts (w : List Nat) : State := fun i => w.count i

theorem schedule_counts (ns w : List Nat) : Schedule ns w ↔ counts w = rankAt ns := by
  have hc (w : List Nat) : (bits w).count true = w.count 0 := by
    induction w with
    | nil => simp [bits]
    | cons x w ih => cases x <;> simp [bits] at * <;> assumption
  have hd (w : List Nat) : (bits w).count false = (rest w).length := by
    induction w with
    | nil => simp [bits,rest]
    | cons x w ih => cases x <;> simp [bits,rest] at * <;> assumption
  have e (i : Nat) (w : List Nat) : (rest w).count i = w.count (i+1) := by
    induction w with
    | nil => simp [rest]
    | cons x w ih => cases x <;> simp [rest,List.count_cons,ih]
  induction ns generalizing w with
  | nil =>
    rw [Schedule]
    constructor
    · rintro rfl
      funext i
      simp [counts,rankAt]
    · intro h
      cases w with
      | nil => rfl
      | cons x w => have := congrFun h x; simp [counts,rankAt] at this
  | cons n ns ih =>
    rw [Schedule,Shuffle,hc,hd]
    constructor
    · rintro ⟨⟨a,_⟩,h⟩
      funext i
      cases i with
      | zero => exact a
      | succ i =>
        have e' := congrFun ((ih _).mp h) i
        change w.count (i+1) = rankAt ns i
        rw [← e]
        exact e'
    · intro h
      have ex : Schedule ns (rest w) := by
        apply (ih _).mpr
        funext i
        change (rest w).count i = _
        rw [e]
        exact congrFun h (i+1)
      exact ⟨⟨congrFun h 0,schedule_length ex⟩,ex⟩

theorem scheduled_bound (h : Schedule ns v) {j : Nat} (hj : j ∈ v) : j < ns.length := by
  have h' := congrFun ((schedule_counts _ _).mp h) j
  have pos := List.count_pos_iff.mpr hj
  apply Nat.lt_of_not_ge
  intro le
  simp [counts,rankAt,List.getElem?_eq_none le] at h'
  omega

def remaining (ns u : List Nat) (i : Nat) := rankAt ns i - counts u i

theorem remaining_eq (h : Schedule ns (u++v)) : remaining ns u = counts v := by
  funext i
  have e := congrFun ((schedule_counts _ _).mp h) i
  simp only [counts,List.count_append] at e
  simp only [remaining,counts,← e]
  omega

def prior (h : State) (i : Nat) : State :=
  fun j => h j - if i == j then 1 else 0

def later (ns : List Nat) (h : State) (i : Nat) :=
  ((List.range ns.length).map (fun j => if i < j then rankAt ns j - h j else 0)).sum

private theorem count_above (i d : Nat) (w : List Nat) (h : ∀ j ∈ w, j < d) :
    w.countP (fun j => i < j) =
      ((List.range d).map (fun j => if i < j then w.count j else 0)).sum := by
  have aux (r : List Nat) (nd : r.Nodup) (a : Nat) (w : List Nat) :
      (r.map (fun j => if i < j then (a::w).count j else 0)).sum =
      (r.map (fun j => if i < j then w.count j else 0)).sum +
        if a ∈ r ∧ i < a then 1 else 0 := by
    induction r with
    | nil => simp
    | cons b r ih =>
      have d := List.nodup_cons.mp nd
      simp only [List.map_cons,List.sum_cons]
      rw [ih d.2,List.count_cons]
      by_cases e : a = b
      · subst b
        simp [d.1]
        split <;> omega
      · simp [e]
        omega
  induction w with
  | nil =>
    simp only [List.countP_nil,List.count_nil,ite_self]
    generalize List.range d = r
    induction r with
    | nil => simp
    | cons a r ih => simp [← ih]
  | cons x xs ih =>
    rw [List.countP_cons,aux _ List.nodup_range,
      ih (fun j hj => h j (by simp [hj]))]
    simp [List.mem_range,h x (by simp)]

theorem pairs_increment (h : Schedule ns (u++v)) (i : Nat) :
    pairs (u++[i]) = pairs u + later ns (remaining ns u) i := by
  have aux (w : List Nat) : pairs (w++[i]) = pairs w + w.countP (fun j => i < j) := by
    induction w with
    | nil => simp [pairs]
    | cons x w ih =>
      rw [List.cons_append,pairs,pairs,ih,List.countP_cons,List.countP_append,
        List.countP_singleton]
      simp only [decide_eq_true_eq]
      omega
  rw [aux, count_above i ns.length u (fun j hj => scheduled_bound h (by simp [hj]))]
  apply congrArg (fun x => pairs u + x)
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have e := congrFun ((schedule_counts _ _).mp h) j
  simp only [counts,List.count_append] at e
  simp only [remaining,counts,← e]
  split <;> omega
/-- Test every prefix, including the empty prefix. As above, the
input lists reverse the chapter's deletion order. -/
def passes (ok : State → Bool) : List Nat → Prop
  | [] => ok (counts []) = true
  | i::w => ok (counts (i::w)) = true ∧ passes ok w

/-- Count-box recurrence in CCXXIX §5. The first natural number is
the depth (total number of deletions). No memoization is needed to
state its mathematical content. -/
def wordMass (p : Nat) (ns : List Nat) (ok : State → Bool) : Nat → State → Nat
  | 0, h => if ok h then 1 else 0
  | k+1, h => if ok h then
      (((List.range ns.length).filter (fun i => 0 < h i)).map
         (fun i => p^later ns h i * wordMass p ns ok k (prior h i))).sum
    else 0

def passing (s : Selection p ns) (ok : State → Bool)
    (u : List Nat) (zs : History p (Blocks ns)) : Prop :=
  ∃ v, Schedule ns (u++v) ∧ passes ok v ∧ joint (u++v) s zs

private theorem sum_fibers {X : Type} (r : List Nat) (nd : r.Nodup)
    (P : Nat → X → Prop) (sizes : Nat → Nat) (k : Nat)
    (card : ∀ i ∈ r, Count (P i) (k*sizes i))
    (unique : ∀ i j x, P i x → P j x → i = j) :
    Count (fun x => ∃ i ∈ r, P i x) (k * (r.map sizes).sum) := by
  induction r with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.mul_zero]
    apply (Count.empty X).congr
    simp
  | cons i r ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,Nat.mul_add]
    have h := ih d (fun j hj => card j (by simp [hj]))
    apply ((card i (by simp)).disjoint h (by
      rintro x hx ⟨j,hj,h'⟩
      exact no ((unique i j x hx h').symm ▸ hj))).congr
    intro x
    constructor
    · rintro (a|⟨j,hj,b⟩)
      · exact ⟨i,by simp,a⟩
      · exact ⟨j,by simp [hj],b⟩
    · rintro ⟨j,hj,h⟩
      rcases List.mem_cons.mp hj with rfl|e
      · exact Or.inl h
      · exact Or.inr ⟨j,e,h⟩

private theorem move (h : Schedule ns (u++v)) {i : Nat} (hi : 0 < remaining ns u i) :
    Schedule ns ((u++[i]) ++ v.erase i) ∧
    remaining ns (u++[i]) = prior (remaining ns u) i ∧
    (v.erase i).length = v.length - 1 := by
  have e := remaining_eq h
  rw [e] at hi
  have mem := List.count_pos_iff.mp hi
  have hw : Schedule ns ((u++[i]) ++ v.erase i) := by
    rw [List.append_assoc,List.singleton_append,schedule_counts]
    rw [← (schedule_counts _ _).mp h]
    funext j
    exact ((List.perm_cons_erase mem).append_left u).symm.count_eq j
  refine ⟨hw,?_,List.length_erase_of_mem mem⟩
  rw [remaining_eq hw,e]
  funext j
  simp only [counts,prior,List.count_erase]

theorem partial_word_mass (hp : Prime p) (s : Selection p ns) (ok : State → Bool) (k : Nat)
    (h : Schedule ns (u++v)) (len : v.length = k) :
    Count (passing s ok u)
      (selected s * p^pairs u * wordMass p ns ok k (remaining ns u)) := by
  induction k generalizing u v with
  | zero =>
    have hv := List.length_eq_zero_iff.mp len
    subst v
    have hu := schedule_length h
    rw [List.append_nil] at h hu
    have e : remaining ns u = counts [] := remaining_eq (v:=[]) (by simpa)
    rw [wordMass,e]
    by_cases hit : ok (counts []) = true
    · rw [ite_eq_left hit,Nat.mul_one]
      apply (joint_law hp s h).card.congr
      intro zs
      constructor
      · intro hz
        exact ⟨[],by simpa,hit,by simpa⟩
      · rintro ⟨w,hw,_,a⟩
        have l := schedule_length hw
        rw [List.length_append] at l
        rw [List.length_eq_zero_iff.mp (by omega : w.length = 0),List.append_nil] at a
        exact a
    · rw [ite_eq_right hit,Nat.mul_zero]
      apply (Count.empty _).congr
      intro zs
      refine ⟨False.elim,?_⟩
      rintro ⟨w,hw,pass,_⟩
      have l := schedule_length hw
      rw [List.length_append] at l
      rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)] at pass
      exact hit pass
  | succ k ih =>
    have decomp (zs : History p (Blocks ns)) (a : passing s ok u zs) :
        ok (remaining ns u) = true ∧ ∃ i, i < ns.length ∧ 0 < remaining ns u i ∧
          passing s ok (u++[i]) zs := by
      obtain ⟨w,hw,pass,x⟩ := a
      cases w with
      | nil =>
        have l := schedule_length hw
        have m := schedule_length h
        rw [List.append_nil] at l
        rw [List.length_append] at m
        omega
      | cons i w =>
        rw [remaining_eq hw]
        rw [passes] at pass
        exact ⟨pass.1,i,scheduled_bound hw (by simp),List.count_pos_iff.mpr (by simp),
          w,by simpa,pass.2,by simpa⟩
    rw [wordMass]
    by_cases hit : ok (remaining ns u) = true
    · rw [ite_eq_left hit]
      apply (sum_fibers _ (List.nodup_range.filter _) (fun i => passing s ok (u++[i]))
        _ _ ?_ ?_).congr
      · intro zs
        constructor
        · rintro ⟨i,_,w,hw,pass,x⟩
          rw [List.append_assoc,List.singleton_append] at hw x
          exact ⟨i::w,hw,⟨by rw [← remaining_eq hw]; exact hit,pass⟩,x⟩
        · intro hz
          obtain ⟨i,a,b,c⟩ := (decomp _ hz).2
          exact ⟨i,by simp [a,b],c⟩
      · intro i hi
        have hb : 0 < remaining ns u i := by simpa using (List.mem_filter.mp hi).2
        obtain ⟨hw,priorEq,eraseLen⟩ := move h hb
        have stepCount := ih hw (by omega)
        rw [priorEq,pairs_increment h i,Nat.pow_add] at stepCount
        rw [← Nat.mul_assoc] at stepCount
        rw [← Nat.mul_assoc]
        exact stepCount
      · rintro i j zs ⟨w,hw,_,a⟩ ⟨w',hw',_,b⟩
        have eq := word_unique hp s zs hw hw' a b
        simp only [List.append_assoc,List.singleton_append] at eq
        exact (List.cons.inj (List.append_cancel_left eq)).1
    · rw [ite_eq_right hit,Nat.mul_zero]
      apply (Count.empty _).congr
      exact fun zs => ⟨False.elim,fun h => hit (decomp zs h).1⟩
private theorem schedule_exists (hp : Prime p) (ns : List Nat) : ∃ v, Schedule ns v := by
  obtain ⟨r,_,c,l⟩ := (all_blocks hp ns).card
  cases r with
  | nil =>
    have := flags_positive hp ns.sum
    simp at l
    omega
  | cons z r =>
    have h := (c z).mp (by simp)
    rw [← unrestricted_valid hp ns] at h
    obtain ⟨v,hv,_⟩ := (word_coverage hp _ _).mp h
    exact ⟨v,hv⟩

/-- Count actual ambient histories satisfying all local event constraints
and the prescribed count-box test at every prefix. -/
theorem weighted_recurrence (hp : Prime p) (s : Selection p ns) (ok : State → Bool) :
    Count (fun zs => ∃ v, Schedule ns v ∧ passes ok v ∧ joint v s zs)
      (selected s * wordMass p ns ok ns.sum (rankAt ns)) := by
  obtain ⟨v,h⟩ := schedule_exists hp ns
  have e : remaining ns [] = rankAt ns := by funext i; simp [remaining,counts]
  have c := partial_word_mass (u:=[]) (v:=v) hp s ok ns.sum h (schedule_length h)
  rw [e,pairs,Nat.pow_zero,Nat.mul_one] at c
  exact c

theorem Count.unique {α : Type} {P : α → Prop} {a b : Nat}
    (c : Count P a) (d : Count P b) : a = b := by
  obtain ⟨r,nr,cr,lr⟩ := c
  obtain ⟨t,nt,ct,lt⟩ := d
  have x := nr.length_le_of_subset (l₂:=t) (fun {x} h => (ct x).mpr ((cr x).mp h))
  have y := nt.length_le_of_subset (l₂:=r) (fun {x} h => (cr x).mpr ((ct x).mp h))
  omega

theorem recurrence_normalization (hp : Prime p) (ns : List Nat) :
    wordMass p ns (fun _ => true) ns.sum (rankAt ns) = multinomial p ns := by
  have k := weighted_recurrence hp (unrestricted hp ns) (fun _ => true)
  have e : Count (localEvents (unrestricted hp ns))
      (selected (unrestricted hp ns) * wordMass p ns (fun _ => true) ns.sum (rankAt ns)) := by
    apply k.congr
    intro zs
    rw [word_coverage hp]
    have h (v : List Nat) : passes (fun _ => true) v := by
      induction v <;> simp_all only [passes,and_self]
    simp only [h,true_and]
  have eq := e.unique (product_law hp _).card
  rw [unrestricted_count hp] at eq
  have pos : 0 < internal p ns := by
    clear eq e k
    induction ns with
    | nil => exact Nat.zero_lt_one
    | cons n ns ih => exact Nat.mul_pos (flags_positive hp n) ih
  exact Nat.eq_of_mul_eq_mul_left pos eq

end Recurrence

section Reindex

variable {I J : Type} {p n : Nat}

structure Coordinates (I J : Type) where
  move : I → J
  back : J → I
  left : ∀ i, back (move i) = i
  right : ∀ j, move (back j) = j

def Coordinates.reverse (f : Coordinates I J) : Coordinates J I :=
  ⟨f.back,f.move,f.right,f.left⟩

def reorder (f : Coordinates I J) (S : Intermediate p I) : Intermediate p J where
  mem y := S.mem (y ∘ f.move)
  closed := fun hx hy k => S.closed hx hy k
  multiples y := S.multiples (y ∘ f.move)

theorem undo (f : Coordinates I J) (S : Intermediate p I) :
    reorder f.reverse (reorder f S) = S := by
  apply ext
  intro x
  change S.mem (fun i => x (f.back (f.move i))) ↔ S.mem x
  simp [f.left]

theorem reorder_bottom (f : Coordinates I J) :
    reorder f (bottom p I) = bottom p J := by
  apply ext
  intro y
  constructor
  · rintro ⟨x,e⟩
    refine ⟨x ∘ f.back,?_⟩
    funext j
    have eq := congrFun e (f.back j)
    simp only [Function.comp_apply,f.right,mul] at *
    exact eq
  · rintro ⟨x,rfl⟩
    exact (reorder f _).multiples x

theorem reorder_step (f : Coordinates I J) {S T : Intermediate p I} (h : Step S T) :
    Step (reorder f S) (reorder f T) := by
  obtain ⟨le,r,hr,l⟩ := h
  let g (x : Vec I) := x ∘ f.back
  have inv (x : Vec I) : g x ∘ f.move = x := funext fun i => congrArg x (f.left i)
  refine ⟨fun _ h => le h,r.map g,⟨?_,?_,?_⟩,by simp [l]⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    change T.mem (g x ∘ f.move)
    rw [inv]
    exact hr.inside x hx
  · intro y hy
    obtain ⟨x,hx,e⟩ := hr.cover (y ∘ f.move) hy
    refine ⟨g x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    change S.mem (diff (y ∘ f.move) (g x ∘ f.move))
    rw [inv]
    exact e
  · apply List.pairwise_map.mpr
    apply hr.apart.imp
    intro x y h e
    change S.mem (diff (g x ∘ f.move) (g y ∘ f.move)) at e
    rw [inv,inv] at e
    exact h e

def renumber (f : Coordinates I J) (xs : Chains p I) : Chains p J :=
  ⟨xs.val.map (reorder f),by
    have go {S : Intermediate p I} (l : History p I) (h : Path S l) :
        Path (reorder f S) (l.map (reorder f)) := by
      induction l generalizing S with
      | nil =>
        rw [Path] at h
        rw [h]; rfl
      | cons T ts ih =>
        rw [Path] at h
        exact ⟨reorder_step f h.1, ih h.2⟩
    rw [← reorder_bottom f]
    exact go _ xs.property⟩

theorem renumber_inverse (f : Coordinates I J) (xs : Chains p I) :
    renumber f.reverse (renumber f xs) = xs := by
  apply Subtype.ext
  simp [renumber,List.map_map,Function.comp_def,undo]

private def stepCoord (f : Coordinates (Fin n) (Coord n)) :
    Coordinates (Fin (n+1)) (Sum Unit (Coord n)) :=
  ⟨Fin.cases (.inl ()) (fun i => .inr (f.move i)),
    Sum.elim (fun _ => 0) (fun j => (f.back j).succ),
    by intro i; cases i using Fin.cases <;> simp [f.left],
    by intro j; cases j <;> simp [f.right]⟩

def toCoord : (n : Nat) → Coordinates (Fin n) (Coord n)
  | 0 => ⟨Fin.elim0,Empty.elim,fun i => Fin.elim0 i, fun j => nomatch j⟩
  | n+1 => stepCoord (toCoord n)

end Reindex
section Recombination

variable {p d : Nat} {r : Fin d → Nat}

abbrev ChainTuple (p : Nat) (r : Fin d → Nat) := ∀ i, Chains p (Fin (r i))

def rankList : {d : Nat} → (Fin d → Nat) → List Nat
  | 0, _ => []
  | _+1, r => r 0 :: rankList (fun i => r i.succ)

def point (hp : Prime p) : {d : Nat} → {r : Fin d → Nat} → ChainTuple p r → Selection p (rankList r)
  | 0, _, _ => .nil
  | d+1, r, L => .cons (Event.singleton hp (renumber (toCoord (r 0)) (L 0)).property)
    (point hp (r:=fun i : Fin d => r i.succ) (fun i => L i.succ))

theorem point_count (hp : Prime p) (L : ChainTuple p r) : selected (point hp L) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 1 * selected (point hp (r:=fun i : Fin d => r i.succ) (fun i => L i.succ)) = 1
    rw [Nat.one_mul]
    exact ih _

theorem point_unique (hp : Prime p) {L L' : ChainTuple p r} {w w' : List Nat}
    {zs : History p (Blocks (rankList r))} (hw : Schedule (rankList r) w)
    (hw' : Schedule (rankList r) w') (a : joint w (point hp L) zs)
    (b : joint w' (point hp L') zs) : L = L' ∧ w = w' := by
  induction d generalizing w w' with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),
      (show w = [] from hw).trans (show w' = [] from hw').symm⟩
  | succ d ih =>
    rw [rankList,Schedule] at hw hw'
    change Join (· = (renumber (toCoord (r 0)) (L 0)).val)
      (joint (rest w) (point hp (r:=fun i : Fin d => r i.succ) (fun i => L i.succ)))
      (· = bits w) zs at a
    change Join (· = (renumber (toCoord (r 0)) (L' 0)).val)
      (joint (rest w') (point hp (r:=fun i : Fin d => r i.succ) (fun i => L' i.succ)))
      (· = bits w') zs at b
    obtain ⟨_,ys,_,rfl,hy,_,rfl,h⟩ := a
    obtain ⟨_,ys',_,rfl,hy',_,rfl,h'⟩ := b
    have eq := follows_unique hp (by rw [first_bottom]; exact (renumber _ _).property)
      (by rw [second_bottom]; exact (joint_law hp _ hw.2).valid _ hy) h h'
    rw [← eq.2.1] at hy'
    obtain ⟨tl,wr⟩ := ih hw.2 hw'.2 hy hy'
    have one : L 0 = L' 0 := by
      have hh := congrArg (renumber (toCoord (r 0)).reverse)
        (show renumber (toCoord (r 0)) (L 0) = renumber (toCoord (r 0)) (L' 0) from
          Subtype.ext eq.1)
      rwa [renumber_inverse,renumber_inverse] at hh
    refine ⟨?_,merge_unique eq.2.2 wr⟩
    funext j
    cases j using Fin.cases with
    | zero => exact one
    | succ i => exact congrFun tl i
theorem point_realizes (hp : Prime p) {w : List Nat} (hw : Schedule (rankList r) w)
    {zs : History p (Blocks (rankList r))} (hz : joint w (unrestricted hp (rankList r)) zs) :
    ∃ L : ChainTuple p r, joint w (point hp L) zs := by
  induction d generalizing w with
  | zero => exact ⟨fun i => Fin.elim0 i,hz⟩
  | succ d ih =>
    rw [rankList,Schedule] at hw
    let tail (i : Fin d) := r i.succ
    change Join (Valid p (Coord (r 0)))
      (joint (rest w) (unrestricted hp (rankList tail))) (· = bits w) zs at hz
    obtain ⟨xs,ys,b,hx,hy,hb,be,f⟩ := hz
    obtain ⟨M,hm⟩ := ih hw.2 hy
    let x := renumber (toCoord (r 0)).reverse ⟨xs,hx⟩
    let L : ChainTuple p r := Fin.cases x M
    have eq : renumber (toCoord (r 0)) x = ⟨xs,hx⟩ :=
      renumber_inverse (toCoord (r 0)).reverse ⟨xs,hx⟩
    refine ⟨L,?_⟩
    change Join (· = (renumber (toCoord (r 0)) (L 0)).val)
      (joint (rest w) (point hp (r:=tail) (fun i => L i.succ))) (· = bits w) zs
    have ee : (fun i : Fin d => L i.succ) = M := by funext i; simp [L]
    rw [ee]
    exact ⟨xs,ys,b,(congrArg Subtype.val eq).symm,hm,hb,be,f⟩

theorem point_coverage (hp : Prime p) (zs : History p (Blocks (rankList r))) :
    Valid p _ zs ↔ ∃ w, Schedule (rankList r) w ∧
      ∃ L : ChainTuple p r, joint w (point hp L) zs := by
  constructor
  · intro h
    rw [← unrestricted_valid hp (rankList r)] at h
    obtain ⟨w,hw,hz⟩ := (word_coverage hp _ _).mp h
    exact ⟨w,hw,point_realizes hp hw hz⟩
  · rintro ⟨w,hw,L,hz⟩
    exact (joint_law hp _ hw).valid _ hz

def TupleEvent (hp : Prime p) (P : List Nat → ChainTuple p r → Prop)
    (w : List Nat) (zs : History p (Blocks (rankList r))) : Prop :=
  ∃ L, P w L ∧ joint w (point hp L) zs

def AmbientEvent (hp : Prime p) (P : List Nat → ChainTuple p r → Prop)
    (zs : History p (Blocks (rankList r))) : Prop :=
  ∃ w, Schedule (rankList r) w ∧ TupleEvent hp P w zs

theorem tuple_count (hp : Prime p) {P : List Nat → ChainTuple p r → Prop}
    {w : List Nat} (hw : Schedule (rankList r) w) {k : Nat} (e : Count (P w) k) :
    Count (TupleEvent hp P w) (k*p^pairs w) := by
  apply e.fibers (Q:=fun L => joint w (point hp L))
  · intro L _
    have c := (joint_law hp (point hp L) hw).card
    rw [point_count hp,Nat.one_mul] at c
    exact c
  · intro x y _ _ zs u v
    exact (point_unique hp hw hw u v).1

private def wordList (d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range d).flatMap (fun x => (wordList d k).map (List.cons x))

private theorem all_words {ns w : List Nat} (h : Schedule ns w) :
    w ∈ wordList ns.length ns.sum := by
  have bound (v : List Nat) (hv : ∀ i ∈ v, i < ns.length) :
      v ∈ wordList ns.length v.length := by
    induction v with
    | nil => simp [wordList]
    | cons i v ih =>
      rw [List.length_cons,wordList]
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (hv i (by simp)),
        List.mem_map.mpr ⟨v,ih (fun j hj => hv j (by simp [hj])),rfl⟩⟩
  rw [← schedule_length h]
  exact bound _ (fun _ hx => scheduled_bound h hx)
def NoMore {A : Type} (P Q : A → Prop) : Prop :=
  ∃ a b, Count P a ∧ Count Q b ∧ a ≤ b

/-- Recombine any pointwise comparison on uniform tuples, even when
the tests depend on the word and jointly on all internal flags. -/
theorem recombine (hp : Prime p) {P Q : List Nat → ChainTuple p r → Prop}
    (cmp : ∀ w, Schedule (rankList r) w → NoMore (P w) (Q w)) :
    NoMore (AmbientEvent hp P) (AmbientEvent hp Q) := by
  let event (R : List Nat → ChainTuple p r → Prop) (ws : List (List Nat)) :=
    fun zs => ∃ w ∈ ws, Schedule (rankList r) w ∧ TupleEvent hp R w zs
  have work (ws : List (List Nat)) : NoMore (event P ws) (event Q ws) := by
    induction ws with
    | nil =>
      simp only [event,List.not_mem_nil,false_and,exists_const]
      exact ⟨0,0,Count.empty _,Count.empty _,Nat.le_refl _⟩
    | cons w ws ih =>
      by_cases good : Schedule (rankList r) w ∧ w ∉ ws
      · obtain ⟨a,b,c,d,le⟩ := cmp _ good.1
        obtain ⟨s,t,cs,ct,lt⟩ := ih
        have add {R : List Nat → ChainTuple p r → Prop} {x y : Nat}
            (cw : Count (R w) x) (cr : Count (event R ws) y) :
            Count (event R (w::ws)) (x*p^pairs w+y) := by
          apply ((tuple_count hp good.1 cw).disjoint cr (by
            rintro zs ⟨L,_,h⟩ ⟨v,hv,ok,L',_,h'⟩
            have eq := (point_unique hp good.1 ok h h').2
            exact good.2 (eq.symm ▸ hv))).congr
          intro zs
          constructor
          · rintro (e|⟨v,hv,e⟩)
            · exact ⟨w,by simp,good.1,e⟩
            · exact ⟨v,by simp [hv],e⟩
          · rintro ⟨v,hv,ok,e⟩
            rcases List.mem_cons.mp hv with rfl|a
            · exact Or.inl e
            · exact Or.inr ⟨_,a,ok,e⟩
        exact ⟨_,_,add c cs,add d ct,Nat.add_le_add (Nat.mul_le_mul_right _ le) lt⟩
      · have e (R : List Nat → ChainTuple p r → Prop) : event R (w::ws) = event R ws := by
          funext zs
          apply propext
          constructor
          · rintro ⟨v,hv,ok,h⟩
            rcases List.mem_cons.mp hv with rfl|a
            · exact ⟨_,Classical.byContradiction (fun no => good ⟨ok,no⟩),ok,h⟩
            · exact ⟨_,a,ok,h⟩
          · rintro ⟨v,hv,h⟩
            exact ⟨v,by simp [hv],h⟩
        rw [e,e]
        exact ih
  have e (R : List Nat → ChainTuple p r → Prop) :
      AmbientEvent hp R = event R (wordList (rankList r).length (rankList r).sum) := by
    funext zs
    exact propext ⟨fun ⟨w,hw,h⟩ => ⟨w,all_words hw,hw,h⟩,fun ⟨w,_,h⟩ => ⟨w,h⟩⟩
  rw [e,e]
  exact work _

theorem count_predicate {A : Type} (outcomes : List A) (nd : outcomes.Nodup)
    (all : ∀ a, a ∈ outcomes) (P : A → Prop) [DecidablePred P] :
    Count P (outcomes.countP (fun a => decide (P a))) := by
  rw [List.countP_eq_length_filter]
  exact ⟨_,nd.filter _,fun x => by simp [all],rfl⟩

end Recombination

section Complement

variable {p n m k : Nat} {I J : Type}
  {W : Mixed p I J} {as : History p I} {bs : History p J}
  {w : List Bool} {zs : History p (Sum I J)}

/-- In ascending time k, the section on the first piece consists of
multiples of p, and projection to the second piece is onto. These are
the complementary residual spaces of CCXXIX §6. -/
def ComplementAt : Nat → Mixed p I J → History p (Sum I J) → Prop
  | 0, W, _ => first W = bottom p I ∧ second W = top p J
  | _+1, _, [] => False
  | k+1, _, Z::zs => ComplementAt k Z zs

theorem bottom_le (T : Intermediate p I) : Incl (bottom p I) T := by
  rintro _ ⟨x,rfl⟩
  exact T.multiples x

theorem no_first (hp : Prime p) {A : Intermediate p I} (s : Step (first W) A) :
    A ≠ bottom p I := by
  intro e
  apply step_ne hp s
  exact ext fun x => ⟨fun h => bottom_le _ (e ▸ h), fun h => s.1 h⟩

theorem no_second (hp : Prime p) {B : Intermediate p J} (s : Step (second W) B) :
    second W ≠ top p J := by
  intro e
  apply step_ne hp s
  exact ext fun x => ⟨fun _ => by rw [e]; trivial, fun h => s.1 h⟩

def front (n m : Nat) := List.replicate m false ++ List.replicate n true

theorem front_shuffle (n m : Nat) : Shuffle n m (front n m) := by
  simp [Shuffle,front,List.count_replicate]

theorem front_cross (n m : Nat) : cross (front n m) = m*n := by
  induction m with
  | zero =>
    simp [front]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,cross,ih]
  | succ m ih =>
    rw [show front n (m+1) = false :: front n m by simp [front,List.replicate_succ]]
    rw [cross,(front_shuffle n m).1,ih,Nat.succ_mul,Nat.add_comm]

private theorem all_first (h : Shuffle n 0 w) : w = List.replicate n true := by
  induction w generalizing n with
  | nil => simp [Shuffle] at h; rw [← h]; rfl
  | cons c w ih =>
    cases c with
    | false => simp [Shuffle] at h
    | true =>
      simp [Shuffle] at h
      rw [← h.1,List.replicate_succ]
      exact congrArg (List.cons true) (ih ⟨rfl,h.2⟩)

/-- The complement event occurs at exactly the projected second rank
in ascending time, with the entire first block deleted first. -/
theorem complement_iff (hp : Prime p) (ha : Path (first W) as) (hb : Path (second W) bs)
    (hw : Shuffle as.length bs.length w) (h : Follows W as bs w zs) (k : Nat) :
    ComplementAt k W zs ↔
      first W = bottom p I ∧ k = bs.length ∧ w = front as.length bs.length := by
  induction w generalizing W as bs zs k with
  | nil =>
    simp [Shuffle] at hw
    have ea := List.length_eq_zero_iff.mp hw.1.symm
    have eb := List.length_eq_zero_iff.mp hw.2.symm
    subst as bs
    cases zs with
    | nil =>
      rw [Path] at hb
      cases k <;> simp [ComplementAt,front,hb]
    | cons => simp [Follows] at h
  | cons c w ih =>
    cases zs with
    | nil => cases c <;> cases as <;> cases bs <;> simp [Follows] at h
    | cons Z zs =>
      cases c
      · cases bs with
        | nil => simp [Shuffle] at hw
        | cons B bs =>
          simp [Shuffle] at hw
          rw [Path] at hb
          rw [Follows] at h
          cases k with
          | zero => simp [ComplementAt,no_second hp hb.1]
          | succ k =>
            rw [ComplementAt,ih (by rw [h.1.2.1]; exact ha)
              (by rw [h.1.2.2]; exact hb.2) hw h.2 k,h.1.2.1]
            simp [front,List.replicate_succ]
      · cases as with
        | nil => simp [Shuffle] at hw
        | cons A as =>
          simp [Shuffle] at hw
          rw [Path] at ha
          rw [Follows] at h
          have alt : (true :: w = front (A::as).length bs.length) ↔ bs = [] := by
            cases bs with
            | nil =>
              have e := all_first (w:=w) (n:=as.length) hw
              simp [e,front,List.replicate_succ]
            | cons => simp [front,List.replicate_succ]
          rw [alt]
          cases k with
          | zero =>
            rw [ComplementAt]
            have equ : second W = top p J ↔ bs = [] := by
              constructor
              · intro e
                rw [e] at hb
                exact (only_nil hp).mp hb
              · rintro rfl
                exact hb
            simp [equ]
            rintro _ rfl; rfl
          | succ k =>
            rw [ComplementAt,ih (by rw [h.1.2.1]; exact ha.2)
              (by rw [h.1.2.2]; exact hb) hw h.2 k,h.1.2.1]
            simp [no_first hp ha.1]
            intro _ _ e
            subst bs
            simp_all
theorem complement_count (hp : Prime p) (e : AllPaths p I n) (f : AllPaths p J m) :
    Count (fun zs : History p (Sum I J) =>
      Valid p _ zs ∧ ComplementAt m (bottom p _) zs) (flags p n * (flags p m * p^(m*n))) := by
  have c := (word_law hp e f (front_shuffle n m)).card
  rw [front_cross] at c
  apply c.congr
  intro zs
  constructor
  · rintro ⟨xs,ys,w,hx,hy,hw,rfl,h⟩
    have a : Path (first (bottom p (Sum I J))) xs := by rw [first_bottom]; exact hx
    have b : Path (second (bottom p (Sum I J))) ys := by rw [second_bottom]; exact hy
    exact ⟨follows_path a b h,(complement_iff hp a b hw h m).mpr
      ⟨first_bottom,(f.size _ hy).symm, by rw [e.size _ hx,f.size _ hy]⟩⟩
  · rintro ⟨hz,hit⟩
    obtain ⟨xs,ys,w,a,b,hw,h⟩ := projected_paths hp hz
    have eq := ((complement_iff hp a b hw h m).mp hit).2.2
    rw [first_bottom] at a
    rw [second_bottom] at b
    rw [e.size _ a,f.size _ b] at eq
    exact ⟨xs,ys,w,a,b,hw,eq,h⟩

theorem Count.subset_le {X : Type} {P Q : X → Prop}
    (c : Count P n) (d : Count Q m) (h : ∀ x, P x → Q x) : n ≤ m := by
  obtain ⟨r,nr,cr,lr⟩ := c
  obtain ⟨t,nt,ct,lt⟩ := d
  rw [← lr,← lt]
  exact nr.length_le_of_subset (fun {x} hx => (ct x).mpr (h x ((cr x).mp hx)))

/-- For any event avoiding the complement, give the numerator bound
before dividing by the total number of chains. -/
theorem complement_obstruction (hp : Prime p) (e : AllPaths p I n) (f : AllPaths p J m)
    {P : History p (Sum I J) → Prop} (c : Count P k)
    (valid : ∀ zs, P zs → Valid p _ zs)
    (safe : ∀ zs, P zs → ¬ ComplementAt m (bottom p _) zs) :
    k + flags p n * (flags p m * p^(m*n)) ≤ flags p (n+m) := by
  have combined := c.disjoint (complement_count hp e f) (fun zs h a => safe zs h a.2)
  exact combined.subset_le (all_sum hp e f).card
    (fun z hz => hz.elim (valid z) And.left)

theorem all_fin (hp : Prime p) (n : Nat) : AllPaths p (Fin n) n := by
  have t := all_coordinates hp n
  let f := toCoord n
  refine ⟨fun _ h => h,?_,?_⟩
  · intro l h
    have e := t.size _ (renumber f ⟨l,h⟩).property
    exact (List.length_map _).symm.trans e
  · obtain ⟨r,nd,c,l⟩ := t.card
    refine ⟨r.map (List.map (reorder f.reverse)),List.pairwise_map.mpr ?_,?_,
      by rw [List.length_map,l]⟩
    · apply List.Pairwise.imp _ nd
      intro x y ne eq
      apply ne
      have inv (T : Intermediate p (Coord n)) : reorder f (reorder f.reverse T) = T :=
        undo f.reverse T
      simpa [List.map_map,Function.comp_def,inv] using congrArg (List.map (reorder f)) eq
    · intro xs
      constructor
      · intro hx
        obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
        exact (renumber f.reverse ⟨ys,(c _).mp hy⟩).property
      · intro hx
        let z := renumber f ⟨xs,hx⟩
        exact List.mem_map.mpr ⟨z.val,(c _).mpr z.property,
          congrArg Subtype.val (renumber_inverse f ⟨xs,hx⟩)⟩

/-- The deletion word with all larger grades first, written in
ascending time. -/
def reverseOrder : List Nat → List Nat
  | [] => []
  | n::ns => List.replicate n 0 ++ (reverseOrder ns).map Nat.succ

private theorem reverse_bits (n : Nat) (w : List Nat) :
    bits (List.replicate n 0 ++ w.map Nat.succ) =
      List.replicate n true ++ List.replicate w.length false := by
  simp only [bits,List.map_append,List.map_replicate,List.map_map]
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.length_cons,Function.comp_apply,List.replicate_succ]
    have eq := List.append_cancel_left ih
    simp [eq]

private theorem reverse_rest (n : Nat) (w : List Nat) :
    rest (List.replicate n 0 ++ w.map Nat.succ) = w := by
  induction n with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction w <;> simp_all [rest]
  | succ n ih => rw [List.replicate_succ,List.cons_append,rest,ih]

theorem reverse_valid (ns : List Nat) : Schedule ns (reverseOrder ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [Schedule,reverseOrder,reverse_bits,reverse_rest,schedule_length ih]
    exact ⟨by simp [Shuffle,List.count_replicate], ih⟩

theorem reverse_pairs (ns : List Nat) : pairs (reverseOrder ns) = 0 := by
  have e (n m : Nat) : cross (List.replicate n true ++ List.replicate m false) = 0 := by
    induction n with
    | zero =>
      simp only [List.replicate_zero,List.nil_append]
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,cross,ih]; simp [List.count_replicate]
    | succ n ih => rw [List.replicate_succ,List.cons_append,cross,ih]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [pairs_split,reverseOrder,reverse_bits,reverse_rest,e,ih]

theorem reverse_count (hp : Prime p) (ns : List Nat) :
    Count (joint (reverseOrder ns) (unrestricted hp ns)) (internal p ns) := by
  have h := word_count hp (reverse_valid ns)
  rw [reverse_pairs,Nat.pow_zero,Nat.mul_one] at h
  exact h

end Complement

section Precedence

open Lean.Grind Std

variable {p : Nat} {ns : List Nat}
  {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Endpoints on fixed internal histories. The two monotonicity laws,
initial separation and terminal common shift are geometric inputs. -/
structure Endpoints (ns : List Nat) (R : Type) [Field R] [LE R] [LT R] where
  last : Nat → Nat → R
  first : Nat → Nat → R
  shift : R
  lastMono : ∀ i, i < ns.length → ∀ a b, a ≤ b → b ≤ rankAt ns i → last i a ≤ last i b
  firstMono : ∀ i, i < ns.length → ∀ a b, a ≤ b → b ≤ rankAt ns i → first i a ≤ first i b
  old : ∀ i, i+1 < ns.length → last i 0 < first (i+1) 0
  finalLast : ∀ i, i < ns.length → last i (rankAt ns i) = last i 0 + shift
  finalFirst : ∀ i, i < ns.length → first i (rankAt ns i) = first i 0 + shift

variable (E : Endpoints ns R)

theorem Endpoints.terminal (i : Nat) (hi : i+1 < ns.length)
    (a : Nat) (ha : a ≤ rankAt ns i) :
    E.last i a < E.first (i+1) (rankAt ns (i+1)) := by
  have le := E.lastMono i (by omega) a _ ha (Nat.le_refl _)
  rw [E.finalLast _ (by omega)] at le
  rw [E.finalFirst _ hi]
  have := E.old i hi
  grind

/-- At each left drop compute the least right count. -/
theorem Endpoints.prerequisites :
    ∃ q : Nat → Nat → Nat, ∀ i, i+1 < ns.length → ∀ a, a ≤ rankAt ns i →
      q i a ≤ rankAt ns (i+1) ∧
      ∀ b, b ≤ rankAt ns (i+1) → (E.last i a < E.first (i+1) b ↔ q i a ≤ b) := by
  classical
  have least (i : Nat) (h : i+1 < ns.length) (a : Nat) (ha : a ≤ rankAt ns i) :=
    ArithmeticFlagControl.least_below
      (fun b => E.last i a < E.first (i+1) b) (rankAt ns (i+1))
      ⟨_,Nat.le_refl _,E.terminal _ h _ ha⟩
  let q (i a : Nat) := if e : i+1 < ns.length ∧ a ≤ rankAt ns i then
      (least i e.1 a e.2).choose else 0
  refine ⟨q,?_⟩
  intro i hi a ha
  have s := (least i hi a ha).choose_spec
  unfold q
  rw [dite_eq_left (And.intro hi ha)]
  refine ⟨s.2 _ (E.terminal _ hi _ ha),?_⟩
  intro b hb
  refine ⟨s.2 b,?_⟩
  intro le
  exact lt_of_lt_of_le s.1 (E.firstMono _ hi _ _ le hb)

structure Drop (ns : List Nat) where
  grade : Nat
  number : Nat
  grade_lt : grade < ns.length
  positive : 0 < number
  inRange : number ≤ rankAt ns grade

def Edge (q : Nat → Nat → Nat) (x y : Drop ns) : Prop :=
  (x.grade = y.grade ∧ x.number < y.number) ∨
    (x.grade = y.grade + 1 ∧ x.number ≤ q y.grade y.number)

inductive Precedes (q : Nat → Nat → Nat) : Drop ns → Drop ns → Prop where
  | edge {x y} : Edge q x y → Precedes q x y
  | trans {x y z} : Precedes q x y → Precedes q y z → Precedes q x z

theorem acyclic {q : Nat → Nat → Nat} (x : Drop ns) : ¬ Precedes q x x := by
  have le {a b : Drop ns} (h : Precedes q a b) :
      a.grade > b.grade ∨ (a.grade = b.grade ∧ a.number < b.number) := by
    induction h with
    | edge h => unfold Edge at h; omega
    | trans _ _ h k => omega
  intro h
  have := le h
  omega

def Done (h : State) (x : Drop ns) : Prop := x.number ≤ h x.grade

def ClosedPrefix (ns : List Nat) (q : Nat → Nat → Nat) (h : State) : Prop :=
  ∀ x y : Drop ns, Precedes q x y → Done h y → Done h x

def Extension (ns : List Nat) (q : Nat → Nat → Nat) : List Nat → Prop
  | [] => ClosedPrefix ns q (counts [])
  | i::w => ClosedPrefix ns q (counts (i::w)) ∧ Extension ns q w

def Feasible (E : Endpoints ns R) (h : State) : Prop :=
  ∀ i, i+1 < ns.length → E.last i (h i) < E.first (i+1) (h (i+1))

omit [OrderedRing R] in
theorem prefix_iff {q : Nat → Nat → Nat}
    (hq : ∀ i, i+1 < ns.length → ∀ a, a ≤ rankAt ns i →
      q i a ≤ rankAt ns (i+1) ∧
      ∀ b, b ≤ rankAt ns (i+1) → (E.last i a < E.first (i+1) b ↔ q i a ≤ b))
    (h : State) (bound : ∀ i, h i ≤ rankAt ns i) :
    Feasible E h ↔ ClosedPrefix ns q h := by
  constructor
  · intro test x y hy
    induction hy with
    | @edge x y edge =>
      intro d
      unfold Done at *
      rcases edge with ⟨eq,lt⟩|⟨eq,le⟩
      · rw [eq]; omega
      · have hi : y.grade+1 < ns.length := eq ▸ x.grade_lt
        have pass := test y.grade hi
        have lower := E.lastMono y.grade y.grade_lt _ _ d (bound y.grade)
        have hit := ((hq _ hi _ y.inRange).2 _ (bound _)).mp (lt_of_le_of_lt lower pass)
        rw [eq]
        exact Nat.le_trans le hit
    | trans _ _ a b => exact fun d => a (b d)
  · intro closed i hi
    by_cases zero : h i = 0
    · rw [zero]
      exact lt_of_lt_of_le (E.old i hi)
        (E.firstMono _ hi _ _ (Nat.zero_le _) (bound _))
    have req := hq i hi (h i) (bound i)
    apply (req.2 _ (bound _)).mpr
    by_cases z : q i (h i) = 0
    · omega
    let x : Drop ns := ⟨i+1,q i (h i),hi,by omega,req.1⟩
    let y : Drop ns := ⟨i,h i,by omega,by omega,bound _⟩
    exact closed x y (.edge (Or.inr ⟨rfl,Nat.le_refl _⟩)) (Nat.le_refl _)
noncomputable def endpointTest (h : State) : Bool := by
  classical
  exact decide (Feasible E h)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem test_iff (h : State) : endpointTest E h = true ↔ Feasible E h := by
  simp [endpointTest]

/-- Every deletion prefix is a lower ideal exactly when it passes
the endpoint tests. The within-grade number of a deletion is its
occurrence number, so each scheduled word lists every drop once. -/
theorem linear_extensions :
    ∃ q : Nat → Nat → Nat,
      (∀ i, i+1 < ns.length → ∀ a, a ≤ rankAt ns i →
        q i a ≤ rankAt ns (i+1) ∧
        ∀ b, b ≤ rankAt ns (i+1) → (E.last i a < E.first (i+1) b ↔ q i a ≤ b)) ∧
      (∀ x : Drop ns, ¬ Precedes q x x) ∧
      ∀ w, Schedule ns w → (passes (endpointTest E) w ↔ Extension ns q w) := by
  obtain ⟨q,hq⟩ := E.prerequisites
  refine ⟨q,hq,acyclic,?_⟩
  have work (w : List Nat) (bound : ∀ i, counts w i ≤ rankAt ns i) :
      passes (endpointTest E) w ↔ Extension ns q w := by
    induction w with
    | nil => rw [passes,Extension,test_iff,prefix_iff E hq _ bound]
    | cons i w ih =>
      rw [passes,Extension,test_iff,prefix_iff E hq _ bound,ih]
      intro j
      have h := bound j
      simp only [counts,List.count_cons] at *
      omega
  intro w hw
  exact work w (by rw [(schedule_counts _ _).mp hw]; exact fun _ => Nat.le_refl _)

/-- Finite weighted extension count for fixed endpoint data. When
conditioning on fixed internal flags use the corresponding singleton
selection. -/
theorem weighted_extensions (hp : Prime p) (s : Selection p ns) :
    ∃ q : Nat → Nat → Nat,
      (∀ x : Drop ns, ¬ Precedes q x x) ∧
      (∀ w, Schedule ns w → (passes (endpointTest E) w ↔ Extension ns q w)) ∧
      Count (fun zs => ∃ w, Schedule ns w ∧ Extension ns q w ∧ joint w s zs)
        (selected s * wordMass p ns (endpointTest E) ns.sum (rankAt ns)) := by
  obtain ⟨q,_,ir,eq⟩ := linear_extensions E
  refine ⟨q,ir,eq,?_⟩
  apply (weighted_recurrence hp s (endpointTest E)).congr
  intro zs
  exact ⟨fun ⟨w,h,a,b⟩ => ⟨w,h,(eq _ h).mp a,b⟩,fun ⟨w,h,a,b⟩ => ⟨w,h,(eq _ h).mpr a,b⟩⟩

theorem reverse_sorted (ns : List Nat) : (reverseOrder ns).Pairwise (· ≤ ·) := by
  induction ns with
  | nil => simp [reverseOrder]
  | cons n ns ih =>
    rw [reverseOrder,List.pairwise_append]
    refine ⟨?_,List.pairwise_map.mpr (ih.imp fun h => Nat.succ_le_succ h),?_⟩
    · induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ,List.pairwise_cons]
        exact ⟨fun _ _ => Nat.zero_le _,ih⟩
    · intro a ha b _
      rw [(List.mem_replicate.mp ha).2]
      exact Nat.zero_le _

theorem reverse_feasible : passes (endpointTest E) (reverseOrder ns) := by
  have work (v u : List Nat) (eq : u ++ v = reverseOrder ns) :
      passes (endpointTest E) v := by
    induction v generalizing u with
    | nil =>
      rw [passes,test_iff]
      intro i hi
      simpa [counts] using E.old i hi
    | cons a v ih =>
      rw [passes,test_iff]
      refine ⟨?_,ih (u++[a]) (by simpa)⟩
      intro i hi
      have hw : Schedule ns (u ++ a::v) := by rw [eq]; exact reverse_valid _
      have bound (j : Nat) : counts (a::v) j ≤ rankAt ns j := by
        rw [← remaining_eq hw]
        exact Nat.sub_le _ _
      by_cases zero : counts (a::v) i = 0
      · rw [zero]
        exact lt_of_lt_of_le (E.old i hi)
          (E.firstMono _ hi _ _ (Nat.zero_le _) (bound _))
      have mem : i ∈ a::v := by
        apply List.count_pos_iff.mp
        unfold counts at zero
        omega
      have sorted := reverse_sorted ns
      rw [← eq,List.pairwise_append] at sorted
      have out : i+1 ∉ u := fun h => Nat.not_succ_le_self i (sorted.2.2 _ h _ mem)
      have endAt : counts (a::v) (i+1) = rankAt ns (i+1) := by
        have h := congrFun ((schedule_counts _ _).mp hw) (i+1)
        simpa [counts,List.count_append,List.count_eq_zero_of_not_mem out] using h
      rw [endAt]
      exact E.terminal _ hi _ (bound i)
  exact work _ [] rfl

theorem reverse_lower (hp : Prime p) (s : Selection p ns) :
    selected s ≤ selected s * wordMass p ns (endpointTest E) ns.sum (rankAt ns) := by
  have c := (joint_law hp s (reverse_valid ns)).card
  rw [reverse_pairs,Nat.pow_zero,Nat.mul_one] at c
  exact c.subset_le (weighted_recurrence hp s _) (fun _ hz =>
    ⟨_,reverse_valid ns,reverse_feasible E,hz⟩)

end Precedence

section Partial

variable {p n m : Nat} {I J : Type} {S T U : Intermediate p I}
    {W Z : Mixed p I J} {A : Intermediate p I} {B : Intermediate p J}

theorem Incl.trans (h : Incl S T) (k : Incl T U) : Incl S U := fun _ hx => k (h hx)
theorem Incl.refl (S : Intermediate p I) : Incl S S := fun _ hx => hx

private theorem coarser {r : List (Vec I)} (h : Reps S T r) (s : Incl S U)
    (t : Incl U T) : ∃ k, Index U T k := by
  classical
  have work (l : List (Vec I)) : ∃ q, q ⊆ l ∧
      (∀ x ∈ l, ∃ y ∈ q, U.mem (diff x y)) ∧
      q.Pairwise (fun x y => ¬ U.mem (diff x y)) := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons x l ih =>
      obtain ⟨q,sub,c,nd⟩ := ih
      by_cases hit : ∃ y ∈ q, U.mem (diff x y)
      · refine ⟨q,fun {_} a => List.mem_cons_of_mem _ (sub a),?_,nd⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · exact hit
        · exact c z e
      · refine ⟨x :: q,List.cons_subset_cons _ sub,?_,List.pairwise_cons.mpr ⟨?_,nd⟩⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|e
          · exact ⟨_,List.mem_cons_self,eq_label.mp rfl⟩
          · obtain ⟨y,hy,d⟩ := c z e
            exact ⟨y,by simp [hy],d⟩
        · exact fun y hy d => hit ⟨y,hy,d⟩
  obtain ⟨q,sub,c,nd⟩ := work r
  refine ⟨q.length,t,q,⟨fun _ a => h.inside _ (sub a),?_,nd⟩,rfl⟩
  intro x hx
  obtain ⟨y,hy,d⟩ := h.cover x hx
  obtain ⟨z,hz,e⟩ := c y hy
  exact ⟨z,hz,eq_label.mp ((eq_label.mpr (s d)).trans (eq_label.mpr e))⟩

theorem refine_step (hp : Prime p) (h : Index S T (p^(n+1))) :
    ∃ U, Step S U ∧ Index U T (p^n) := by
  have ex : ∃ x, T.mem x ∧ ¬ S.mem x := by
    apply Classical.byContradiction
    intro no
    have e : S = T := ext fun x => ⟨fun hx => h.1 hx,
      fun hx => Classical.byContradiction fun o => no ⟨x,hx,o⟩⟩
    rw [e] at h
    have := index_unique h (index_refl T)
    have lt := Nat.pow_lt_pow_right hp.1 (show 0 < n+1 by omega)
    rw [Nat.pow_zero] at lt
    omega
  obtain ⟨x,hx,out⟩ := ex
  have st := adjoin_step hp out
  obtain ⟨k,idx⟩ := coarser h.2.choose_spec.1 st.1 (adjoin_le h.1 hx)
  have e := index_unique (index_mul st idx) h
  rw [Nat.pow_succ] at e
  have hp0 := hp.1
  rw [Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) e] at idx
  exact ⟨_,st,idx⟩

/-- Adjoin a larger first section without changing the second piece. -/
def enlarge (W : Mixed p I J) (A : Intermediate p I) : Mixed p I J where
  mem z := ∃ x, A.mem x ∧ W.mem (diff z (pair x origin))
  closed := by
    rintro z w ⟨x,hx,hz⟩ ⟨y,hy,hw⟩ k
    refine ⟨lin x k y,A.closed hx hy _,?_⟩
    rw [show diff (lin z k w) (pair (lin x k y) origin) =
        lin (diff z (pair x origin)) k (diff w (pair y origin)) by
      funext i; cases i <;> simp [lin,diff,pair,origin] <;> grind]
    exact W.closed hz hw _
  multiples z := by
    refine ⟨origin,A.zero,?_⟩
    rw [show diff (mul p z) (pair origin origin) = mul p z by
      funext i; cases i <;> simp [diff,pair,origin]]
    exact W.multiples z

theorem enlarge_le (h : Incl W Z) (a : Incl A (first Z)) : Incl (enlarge W A) Z := by
  rintro z ⟨x,hx,d⟩
  exact (Z.shift (a hx)).mp (h d)

theorem enlarge_contains (W : Mixed p I J) (A : Intermediate p I) : Incl W (enlarge W A) := by
  intro z hz
  refine ⟨origin,A.zero,?_⟩
  rw [show diff z (pair origin origin) = z by funext i; cases i <;> simp [diff,pair,origin]]
  exact hz

theorem larger_section (ha : Incl (first W) A) : first (enlarge W A) = A := by
  apply ext
  intro x
  constructor
  · rintro ⟨a,ma,e⟩
    rw [show diff (pair x (origin : Vec J)) (pair a origin) = pair (diff x a) origin by
      funext i; cases i <;> simp [pair,diff,origin]] at e
    exact (A.shift ma).mp (ha e)
  · intro hx
    exact ⟨x,hx,eq_label.mp rfl⟩

theorem same_projection (W : Mixed p I J) (A : Intermediate p I) :
    second (enlarge W A) = second W := by
  apply ext
  intro y
  constructor
  · rintro ⟨x,a,_,e⟩
    rw [show diff (pair x y) (pair a origin) = pair (diff x a) y by
      funext i; cases i <;> simp [pair,diff,origin]] at e
    exact ⟨_,e⟩
  · rintro ⟨x,m⟩
    exact ⟨x,enlarge_contains _ _ m⟩

theorem slice_unique {Y : Mixed p I J} (h : Incl W Z) (k : Incl Y Z)
    (a : first W = first Z) (b : first Y = first Z) (e : second W = second Y) :
    W = Y := by
  have sub {X U : Mixed p I J} (hx : Incl X Z) (hu : Incl U Z)
      (a : first U = first Z) (e : second X = second U) : Incl X U := by
    intro z hz
    obtain ⟨x,y,rfl⟩ := decompose z
    obtain ⟨x',h'⟩ : (second U).mem y := e ▸ (show (second X).mem y from ⟨x,hz⟩)
    have d := Z.sub (hx hz) (hu h')
    have eq : diff (pair x y) (pair x' y) = pair (diff x x') origin := by
      funext i; cases i <;> simp [pair,diff,origin]
    rw [eq] at d
    apply (U.shift h').mp
    rw [eq]
    exact (show (first U).mem (diff x x') from a.symm ▸ d)
  exact ext fun _ => ⟨fun t => sub h k b e t, fun t => sub k h a e.symm t⟩
def Above (W : Mixed p I J) (A : Intermediate p I) (B : Intermediate p J)
    (Z : Mixed p I J) : Prop := Incl W Z ∧ first Z = A ∧ second Z = B

/-- At fixed first section, lift any partial step in the second piece.
Use a one-dimensional refinement internally. The intermediate lift is
forced by its endpoint and projection, so no refinement multiplicity
is left in the result. -/
theorem partial_right (hp : Prime p) (b : Index (second W) B (p^m))
    (index : Index (first W) (top p I) n) :
    Count (Above W (first W) B) (n^m) := by
  induction m generalizing W with
  | zero =>
    rw [Nat.pow_zero] at b ⊢
    have e := equal_index (index_refl _) b b.1
    apply (Count.single W).congr
    intro Z
    constructor
    · rintro rfl
      exact ⟨Incl.refl _,rfl,e⟩
    · rintro ⟨le,a,u⟩
      exact slice_unique (Incl.refl Z) le rfl a.symm (u.trans e.symm)
  | succ m ih =>
    obtain ⟨U,step,tail⟩ := refine_step hp b
    have c := second_lifts hp step index
    have f (Y : Mixed p I J) (hit : Next W (first W) U Y) :
        Count (Above Y (first W) B) (n^m) := by
      have idx : Index (first Y) (top p I) n := by rw [hit.2.1]; exact index
      have h := ih (W:=Y) (by rw [hit.2.2]; exact tail) idx
      rw [hit.2.1] at h
      exact h
    rw [Nat.pow_succ,Nat.mul_comm]
    apply (c.fibers f (by
      rintro X Y ⟨_,ax,bx⟩ ⟨_,ay,by'⟩ Z ⟨xz,az,_⟩ ⟨yz,_,_⟩
      exact slice_unique xz yz (ax.trans az.symm) (ay.trans az.symm) (bx.trans by'.symm))).congr
    intro Z
    constructor
    · rintro ⟨Y,⟨s,_,_⟩,le,a,d⟩
      exact ⟨s.1.trans le,a,d⟩
    · rintro ⟨le,a,d⟩
      obtain ⟨y,hy,out⟩ := outside hp step
      obtain ⟨x,hx⟩ : (second Z).mem y := by rw [d]; exact tail.1 hy
      obtain ⟨e₁,e₂⟩ := second_extension hp x out
      exact ⟨_,⟨adjoin_step hp (fun h => out ⟨x,h⟩),e₁,
        e₂.trans (step_pivot hp step hy out)⟩,adjoin_le le hx,a,d⟩

theorem partial_lifts (hp : Prime p) (a : Incl (first W) A)
    (b : Index (second W) B (p^m)) (idx : Index A (top p I) n) :
    Count (Above W A B) (n^m) := by
  have e := larger_section a
  have h := partial_right hp (W:=enlarge W A) (B:=B) (n:=n) (m:=m)
    (by rw [same_projection]; exact b) (by rw [e]; exact idx)
  rw [e] at h
  apply h.congr
  intro Z
  exact ⟨fun ⟨le,e,f⟩ => ⟨(enlarge_contains W A).trans le,e,f⟩,
    fun ⟨le,e,f⟩ => ⟨enlarge_le le (by rw [e]; exact Incl.refl _),e,f⟩⟩

theorem index_enlarge (a : Index (first W) A n) :
    Index W (enlarge W A) n := by
  obtain ⟨_,r,hr,l⟩ := a
  let f (x : Vec I) := pair x (origin : Vec J)
  refine ⟨enlarge_contains _ _,r.map f,⟨?_,?_,?_⟩,by rw [List.length_map,l]⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨x,hr.inside _ hx,eq_label.mp rfl⟩
  · rintro z ⟨x,hx,d⟩
    obtain ⟨y,hy,e⟩ := hr.cover x hx
    refine ⟨f y,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
    rw [← show plus (diff z (pair x origin)) (pair (diff x y) origin) = diff z (f y) by
      funext i; cases i <;> simp [f,pair,plus,diff,origin] <;> omega]
    exact W.add d e
  · apply List.pairwise_map.mpr
    apply hr.apart.imp
    intro x y ne h
    rw [show diff (f x) (f y) = pair (diff x y) origin by
      funext i; cases i <;> simp [f,pair,diff,origin]] at h
    exact ne h

theorem index_project (le : Incl W Z) (a : first W = first Z)
    (b : Index (second W) (second Z) m) : Index W Z m := by
  classical
  have code (y : Vec J) : ∃ x, (second Z).mem y → Z.mem (pair x y) := by
    by_cases h : (second Z).mem y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨origin,fun hy => False.elim (h hy)⟩
  let f (y : Vec J) := pair (code y).choose y
  obtain ⟨_,r,hr,l⟩ := b
  refine ⟨le,r.map f,⟨?_,?_,?_⟩,by rw [List.length_map,l]⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact (code y).choose_spec (hr.inside _ hy)
  · intro z hz
    obtain ⟨x,y,rfl⟩ := decompose z
    obtain ⟨w,hw,⟨d,h⟩⟩ := hr.cover _ ⟨x,hz⟩
    refine ⟨f w,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
    have hit := Z.sub (Z.sub hz ((code w).choose_spec (hr.inside _ hw))) (le h)
    have eq : diff (diff (pair x y) (f w)) (pair d (diff y w)) =
        pair (diff (diff x (code w).choose) d) origin := by
      funext i; cases i <;> simp [f,pair,diff,origin]
    apply (W.shift h).mp
    rw [eq]
    change (first W).mem _
    rw [a]
    exact (show Z.mem _ from eq ▸ hit)
  · apply List.pairwise_map.mpr
    apply hr.apart.imp
    intro y w ne h
    rw [show diff (f y) (f w) =
        pair (diff (code y).choose (code w).choose) (diff y w) by
      funext i; cases i <;> rfl] at h
    exact ne ⟨_,h⟩

theorem index_split (le : Incl W Z) (a : Index (first W) (first Z) n)
    (b : Index (second W) (second Z) m) : Index W Z (m*n) := by
  apply index_mul (index_enlarge a)
  exact index_project (enlarge_le le (Incl.refl _)) (larger_section a.1)
    (by rw [same_projection]; exact b)
def GradedPath : Intermediate p I → History p I → List Nat → Prop
  | W, [], [] => W = top p I
  | W, Z::zs, n::ns => Index W Z (p^n) ∧ GradedPath Z zs ns
  | _, _, _ => False

theorem graded_length {xs : History p I} {ns} (h : GradedPath S xs ns) :
    xs.length = ns.length := by
  induction xs generalizing S ns with
  | nil => cases ns <;> simp_all [GradedPath]
  | cons X xs ih =>
    cases ns with
    | nil => simp [GradedPath] at h
    | cons n ns =>
      rw [GradedPath] at h
      rw [List.length_cons,List.length_cons,ih h.2]

theorem graded_index {xs : History p I} {ns} (h : GradedPath S xs ns) :
    Index S (top p I) (p^ns.sum) := by
  induction xs generalizing S ns with
  | nil =>
    cases ns with
    | nil =>
      rw [GradedPath] at h
      rw [h,List.sum_nil,Nat.pow_zero]
      exact index_refl _
    | cons => simp [GradedPath] at h
  | cons X xs ih =>
    cases ns with
    | nil => simp [GradedPath] at h
    | cons n ns =>
      rw [GradedPath] at h
      rw [List.sum_cons,Nat.pow_add,Nat.mul_comm]
      exact index_mul h.1 (ih h.2)

def offDiagonal : List Nat → List Nat → Nat
  | _::ns, m::ms => ns.sum * m + offDiagonal ns ms
  | _, _ => 0

def Nested : Intermediate p I → History p I → Prop
  | _, [] => True
  | W, Z::zs => Incl W Z ∧ Nested Z zs

def Projects (W : Mixed p I J) (as : History p I) (bs : History p J)
    (zs : History p (Sum I J)) :=
  Nested W zs ∧ zs.map first = as ∧ zs.map second = bs

variable {as : History p I} {bs : History p J}
    {zs : History p (Sum I J)} {ns ms : List Nat}

theorem projected_indices (ha : GradedPath (first W) as ns)
    (hb : GradedPath (second W) bs ms) (h : Projects W as bs zs) :
    GradedPath W zs (List.zipWith (· + ·) ns ms) := by
  obtain ⟨le,rfl,rfl⟩ := h
  induction zs generalizing W ns ms with
  | nil =>
    cases ns <;> cases ms <;> simp_all [GradedPath,eq_top_iff]
  | cons Z zs ih =>
    cases ns <;> cases ms <;> simp only [List.map_cons,GradedPath] at ha hb
    all_goals try contradiction
    rw [Nested] at le
    rw [List.zipWith_cons_cons,GradedPath,Nat.pow_add,Nat.mul_comm]
    exact ⟨index_split le.1 ha.1 hb.1,ih le.2 ha.2 hb.2⟩

theorem partial_pair (hp : Prime p) (ha : GradedPath (first W) as ns)
    (hb : GradedPath (second W) bs ms) (len : ns.length = ms.length) :
    Count (Projects W as bs) (p ^ offDiagonal ns ms) := by
  induction ns generalizing W as bs ms with
  | nil =>
    have xa := graded_length ha
    have xb := graded_length hb
    simp at xa len
    subst as
    have eb : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bs
    simp only [offDiagonal,Nat.pow_zero]
    apply (Count.single []).congr
    intro zs
    cases zs <;> simp [Projects,Nested]
  | cons n ns ih =>
    cases ms with
    | nil => simp at len
    | cons m ms =>
      cases as with
      | nil => simp [GradedPath] at ha
      | cons A as =>
        cases bs with
        | nil => simp [GradedPath] at hb
        | cons B bs =>
          rw [GradedPath] at ha hb
          simp at len
          have c := partial_lifts hp ha.1.1 hb.1 (graded_index ha.2)
          have g (Z : Mixed p I J) (hit : Above W A B Z) :
              Count (Projects Z as bs) (p ^ offDiagonal ns ms) :=
            ih (by rw [hit.2.1]; exact ha.2) (by rw [hit.2.2]; exact hb.2) len
          rw [offDiagonal,Nat.pow_add,Nat.pow_mul]
          apply (cons_count c g).congr
          intro zs
          cases zs with
          | nil => simp [Projects]
          | cons z zs =>
            simp only [Projects,Nested,Above,List.map_cons,List.cons.injEq]
            grind
end Partial

section Allocation

variable {p t : Nat} {ns ds : List Nat}

theorem empty_path (p : Nat) (k : Nat) :
    GradedPath (bottom p Empty) (List.replicate k (bottom p Empty))
      (List.replicate k 0) := by
  induction k with
  | zero =>
    apply ext
    intro x
    exact ⟨fun _ => trivial,fun _ => ⟨origin,by funext i; cases i⟩⟩
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,GradedPath,Nat.pow_zero]
    exact ⟨index_refl _,ih⟩

/-- Fixed internal partial histories. The three indices record the
block ranks, total insertion sizes at each time, and off-diagonal
exponent. Repeated states correspond to a zero local allocation. -/
inductive Allocation (p : Nat) : List Nat → List Nat → Nat → Type where
  | nil (k : Nat) : Allocation p [] (List.replicate k 0) 0
  | cons {n t : Nat} {ns xs ys : List Nat} {a : History p (Coord n)}
      (h : GradedPath (bottom p _) a xs) (l : xs.length = ys.length)
      (tail : Allocation p ns ys t) :
      Allocation p (n::ns) (List.zipWith (· + ·) xs ys) (t + offDiagonal xs ys)

def realizes : {ns ds : List Nat} → {t : Nat} → Allocation p ns ds t →
    History p (Blocks ns) → Prop
  | _, _, _, .nil k, zs => zs = List.replicate k (bottom p Empty)
  | _, _, _, .cons (a:=a) _ _ tail, zs =>
      Nested (bottom p _) zs ∧ zs.map first = a ∧ realizes tail (zs.map second)

theorem allocated_path (D : Allocation p ns ds t)
    {zs : History p (Blocks ns)} (h : realizes D zs) : GradedPath (bottom p _) zs ds := by
  induction D with
  | nil k =>
    rw [realizes] at h
    rw [h]
    exact empty_path p k
  | @cons n t ns xs ys a ha len tail ih =>
    rw [realizes] at h
    exact projected_indices (W:=bottom p (Sum (Coord n) (Blocks ns))) (as:=a) (bs:=zs.map second)
      (by rw [first_bottom]; exact ha) (by rw [second_bottom]; exact ih h.2.2)
      ⟨h.1,h.2.1,rfl⟩

/-- CCXXIX §9, prescribed partial flags in all projected pieces.
The off-diagonal sum counts a later-grade insertion against all
strictly future earlier-grade insertions, hence excludes ties. -/
theorem allocation_multiplicity (hp : Prime p) (D : Allocation p ns ds t) :
    Count (realizes D) (p^t) := by
  induction D with
  | nil k =>
    rw [Nat.pow_zero]
    exact Count.single _
  | @cons n t ns xs ys a ha len tail ih =>
    have c (bs : History p (Blocks ns)) (h : realizes tail bs) :
        Count (Projects (bottom p (Sum (Coord n) (Blocks ns))) a bs)
          (p ^ offDiagonal xs ys) := by
      exact partial_pair hp (by rw [first_bottom]; exact ha)
        (by rw [second_bottom]; exact allocated_path tail h) len
    rw [Nat.pow_add]
    apply (ih.fibers c (by
      rintro bs bs' _ _ zs ⟨_,_,e⟩ ⟨_,_,e'⟩
      exact e.symm.trans e')).congr
    intro zs
    change _ ↔ Nested (bottom p _) zs ∧ zs.map first = a ∧ realizes tail (zs.map second)
    constructor
    · rintro ⟨bs,h,hz,eq,rfl⟩
      exact ⟨hz,eq,h⟩
    · rintro ⟨hz,eq,h⟩
      exact ⟨_,h,hz,eq,rfl⟩

end Allocation

section Refinement

variable {p n m k : Nat} {I J X Y : Type}
    {S T U : Intermediate p I}

theorem finite_subset {P : X → Prop} (r : List X) (all : ∀ x, P x → x ∈ r) :
    ∃ k, Count P k := by
  classical
  induction r generalizing P with
  | nil =>
    exact ⟨0,(Count.empty X).congr (fun x => ⟨False.elim,fun h => by
      have := all _ h; contradiction⟩)⟩
  | cons a r ih =>
    obtain ⟨k,c⟩ := ih (P:=fun x => P x ∧ x ≠ a)
      (fun x h => (List.mem_cons.mp (all _ h.1)).resolve_left h.2)
    by_cases h : P a
    · refine ⟨1+k,((Count.single a).disjoint c (fun _ eq e => e.2 eq)).congr ?_⟩
      intro x
      by_cases e : x = a
      · simp [e,h]
      · simp [e]
    · refine ⟨k,c.congr ?_⟩
      intro x
      exact ⟨And.left,fun hx => ⟨hx,fun e => h (e ▸ hx)⟩⟩

private theorem partition {P : X → Prop} {Q : Y → Prop} (c : Count P n)
    (R : Y → X → Prop) (size : ∀ y, Q y → Count (R y) m)
    (co : ∀ x, P x ↔ ∃ y, Q y ∧ R y x)
    (un : ∀ a b, Q a → Q b → ∀ x, R a x → R b x → a = b)
    (pos : 0 < m) : ∃ k, Count Q k ∧ k*m = n := by
  classical
  have original := c
  obtain ⟨r,_,cr,_⟩ := c
  have pick (x : X) (h : x ∈ r) := (co x).mp ((cr x).mp h)
  let f (z : {x // x ∈ r}) := (pick z.val z.property).choose
  have all (y : Y) (hy : Q y) : y ∈ r.attach.map f := by
    obtain ⟨s,_,cs,l⟩ := size y hy
    cases s with
    | nil => simp at l; omega
    | cons x s =>
      have hit := (cs x).mp List.mem_cons_self
      have hx := (cr x).mpr ((co _).mpr ⟨y,hy,hit⟩)
      have e := (pick x hx).choose_spec
      exact List.mem_map.mpr ⟨⟨x,hx⟩,List.mem_attach _ _,un _ _ e.1 hy x e.2 hit⟩
  obtain ⟨k,e⟩ := finite_subset _ all
  exact ⟨_,e,((e.fibers size un).congr (fun x => (co x).symm)).unique original⟩

def Member (S T : Intermediate p I) (q : Quotient (cosets S)) : Prop :=
  ∃ x, T.mem x ∧ label S x = q

theorem member_count (h : Index S T n) : Count (Member S T) n := by
  obtain ⟨le,r,hr,l⟩ := h
  obtain ⟨nd,c⟩ := hr.labels le
  refine ⟨r.map (label S),nd,?_,by rw [List.length_map,l]⟩
  intro q
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hr.inside x hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (c x).mpr hx

theorem nonzero_count (h : Index S T n) :
    Count (fun q => Member S T q ∧ q ≠ label S origin) (n-1) := by
  classical
  obtain ⟨r,nd,c,l⟩ := member_count h
  obtain ⟨k,e⟩ := finite_subset (P:=fun q => Member S T q ∧ q ≠ label S origin)
    r (fun x hx => (c _).mpr hx.1)
  have both := e.disjoint (Count.single (label S origin)) (fun _ hx he => hx.2 he)
  have a : Count (Member S T) (k+1) := by
    apply both.congr
    intro q
    by_cases eq : q = label S origin
    · have he : Member S T q := ⟨_,T.zero,eq.symm⟩
      exact ⟨fun _ => he,fun _ => Or.inr eq⟩
    · simp [eq]
  rw [← a.unique (member_count h),Nat.add_sub_cancel]
  exact e

theorem small_step_count (hp : Prime p) (h : Index S T (p^(n+1))) :
    Count (fun U => Step S U ∧ Incl U T) (qInt p (n+1)) := by
  have hp0 := hp.1
  let R (U : Intermediate p I) (q : Quotient (cosets S)) :=
    Member S U q ∧ q ≠ label S origin
  have co : ∀ q, R T q ↔ ∃ U, (Step S U ∧ Incl U T) ∧ R U q := by
    intro q
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ne⟩
      have out : ¬ S.mem x := fun hit => ne (eq_label.mpr (S.sub hit S.zero))
      exact ⟨_,⟨adjoin_step hp out,adjoin_le h.1 hx⟩,⟨x,mem_adjoin _ _,rfl⟩,ne⟩
    · rintro ⟨U,⟨_,le⟩,⟨x,hx,rfl⟩,ne⟩
      exact ⟨⟨x,le hx,rfl⟩,ne⟩
  have un (U V : Intermediate p I) (a : Step S U ∧ Incl U T)
      (b : Step S V ∧ Incl V T) (q) (u : R U q) (v : R V q) : U = V := by
    obtain ⟨⟨x,hx,rfl⟩,ne⟩ := u
    obtain ⟨⟨y,hy,he⟩,_⟩ := v
    have out : ¬ S.mem x := fun hit => ne (eq_label.mpr (S.sub hit S.zero))
    have hx' := (V.shift hy).mp (b.1.1 (eq_label.mp he.symm))
    exact (step_pivot hp a.1 hx out).symm.trans (step_pivot hp b.1 hx' out)
  obtain ⟨k,c,e⟩ := partition (nonzero_count h) R
    (fun _ h => nonzero_count h.1) co un (by omega)
  have := qInt_spec hp (n+1)
  rwa [Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1)
    (by omega : qInt p (n+1) * (p-1) = k * (p-1))]

def Segment (T : Intermediate p I) : Intermediate p I → History p I → Prop
  | W, [] => W = T
  | W, Z::zs => (Step W Z ∧ Incl Z T) ∧ Segment T Z zs

theorem segment_size {zs : History p I} (h : Segment T S zs) :
    Index S T (p^zs.length) := by
  induction zs generalizing S with
  | nil =>
    rw [Segment] at h
    rw [h,List.length_nil,Nat.pow_zero]
    exact index_refl _
  | cons Z zs ih =>
    rw [Segment] at h
    rw [List.length_cons,Nat.pow_succ]
    exact index_mul h.1.1 (ih h.2)

theorem one_index (h : Index S T 1) : S = T := equal_index (index_refl _) h h.1

variable {U : Intermediate p I}
theorem next_index (hp : Prime p) (h : Index S T (p^(n+1)))
    (e : Step S U) (le : Incl U T) : Index U T (p^n) := by
  obtain ⟨k,idx⟩ := coarser h.2.choose_spec.1 e.1 le
  have eq := index_unique (index_mul e idx) h
  rw [Nat.pow_succ] at eq
  have hp0 := hp.1
  rwa [Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) eq] at idx

theorem segment_length (hp : Prime p) (h : Index S T (p^n))
    {zs : History p I} (s : Segment T S zs) : zs.length = n := by
  have e := index_unique (segment_size s) h
  rcases Nat.lt_trichotomy zs.length n with a|a|a
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 a)) e)
  · exact a
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 a)) e.symm)

theorem segment_count (hp : Prime p) (h : Index S T (p^n)) :
    Count (Segment T S) (flags p n) := by
  induction n generalizing S with
  | zero =>
    apply (Count.single []).congr
    intro zs
    constructor
    · rintro rfl
      exact one_index h
    · exact fun hz => List.length_eq_zero_iff.mp (segment_length hp h hz)
  | succ n ih =>
    rw [flags_succ,Nat.mul_comm]
    have f (U : Intermediate p I) (e : Step S U ∧ Incl U T) :=
      ih (next_index hp h e.1 e.2)
    apply (cons_count (small_step_count hp h) f).congr
    intro zs
    cases zs with
    | nil =>
      refine ⟨False.elim,fun e => ?_⟩
      have := segment_length hp h e
      simp at this
    | cons => exact Iff.rfl

theorem segment_append {a b : History p I} (x : Segment U S a) (y : Segment T U b) :
    Segment T S (a++b) := by
  induction a generalizing S with
  | nil =>
    rw [Segment] at x
    rw [x]
    exact y
  | cons A a ih =>
    rw [Segment] at x
    exact ⟨⟨x.1.1,x.1.2.trans (segment_size y).1⟩,ih x.2⟩

theorem segment_split {a b : History p I} (x : Segment T S (a++b)) :
    ∃ U, Segment U S a ∧ Segment T U b := by
  induction a generalizing S with
  | nil => exact ⟨S,rfl,x⟩
  | cons A a ih =>
    rw [List.cons_append,Segment] at x
    obtain ⟨U,h,g⟩ := ih x.2
    exact ⟨U,⟨⟨x.1.1,(segment_size h).1⟩,h⟩,g⟩

theorem segment_end {V : Intermediate p I} {a : History p I}
    (x : Segment U S a) (y : Segment V S a) : U = V := by
  induction a generalizing S with
  | nil => exact (Eq.symm x).trans y
  | cons A a ih =>
    rw [Segment] at x y
    exact ih x.2 y.2

private theorem combine_fibers (hp : Prime p) (a : Index S U (p^n)) (b : Index U T (p^m)) :
    Count (fun zs => ∃ xs ys, Segment U S xs ∧ Segment T U ys ∧ zs = xs ++ ys)
      (flags p n * flags p m) := by
  let R (xs zs : History p I) := ∃ ys, Segment T U ys ∧ zs = xs ++ ys
  have f (xs : History p I) (_ : Segment U S xs) : Count (R xs) (flags p m) := by
    obtain ⟨r,nd,c,l⟩ := segment_count hp b
    refine ⟨r.map (fun ys => xs++ys),List.pairwise_map.mpr ?_,?_,by rw [List.length_map,l]⟩
    · apply List.Pairwise.imp _ nd
      intro _ _ ne eq
      exact ne (List.append_cancel_left eq)
    · intro zs
      rw [List.mem_map]
      exact ⟨fun ⟨ys,e,h⟩ => ⟨ys,(c _).mp e,h.symm⟩,fun ⟨ys,e,h⟩ => ⟨ys,(c _).mpr e,h.symm⟩⟩
  apply ((segment_count hp a).fibers f (by
    rintro xs xs' x y _ ⟨ys,_,rfl⟩ ⟨ys',_,e⟩
    exact List.append_inj_left e ((segment_length hp a x).trans (segment_length hp a y).symm))).congr
  intro zs
  exact ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x,y,hx,hy,e⟩,fun ⟨x,y,hx,hy,e⟩ => ⟨x,hx,y,hy,e⟩⟩

theorem intermediate_count (hp : Prime p) (h : Index S T (p^(n+m))) :
    Count (fun U => Index S U (p^n) ∧ Index U T (p^m)) (gauss p n m) := by
  let Q (U : Intermediate p I) := Index S U (p^n) ∧ Index U T (p^m)
  let R (U : Intermediate p I) (zs : History p I) :=
    ∃ xs ys, Segment U S xs ∧ Segment T U ys ∧ zs = xs ++ ys
  have co : ∀ zs, Segment T S zs ↔ ∃ U, Q U ∧ R U zs := by
    intro zs
    constructor
    · intro hz
      have l := segment_length hp h hz
      obtain ⟨U,x,y⟩ := segment_split (a:=zs.take n) (b:=zs.drop n)
        (S:=S) (T:=T) (by rwa [List.take_append_drop])
      have a := segment_size x
      have b := segment_size y
      rw [List.length_take,l,Nat.min_eq_left (by omega)] at a
      rw [List.length_drop,l,show n+m-n=m by omega] at b
      exact ⟨U,⟨a,b⟩,_,_,x,y,(List.take_append_drop _ _).symm⟩
    · rintro ⟨U,_,_,_,x,y,rfl⟩
      exact segment_append x y
  have unique : ∀ U V, Q U → Q V → ∀ zs, R U zs → R V zs → U = V := by
    rintro U V u v zs ⟨xs,ys,x,_,rfl⟩ ⟨xs',ys',x',_,e⟩
    have eq := List.append_inj_left e
      ((segment_length hp u.1 x).trans (segment_length hp v.1 x').symm)
    subst xs'
    exact segment_end x x'
  have pos := Nat.mul_pos (flags_positive hp n) (flags_positive hp m)
  obtain ⟨k,c,e⟩ := partition (segment_count hp h) R
    (fun _ z => combine_fibers hp z.1 z.2) co unique pos
  rwa [Nat.eq_of_mul_eq_mul_right pos ((gaussian_normalization hp n m).trans e.symm)]
theorem graded_count (hp : Prime p) {ds : List Nat} (h : Index S (top p I) (p^ds.sum)) :
    Count (fun zs => GradedPath S zs ds) (multinomial p ds) := by
  induction ds generalizing S with
  | nil =>
    apply (Count.single []).congr
    intro zs
    cases zs with
    | nil => exact ⟨fun _ => one_index h,fun _ => rfl⟩
    | cons => simp [GradedPath]
  | cons n ds ih =>
    rw [List.sum_cons] at h
    rw [multinomial]
    have f (U : Intermediate p I) (e : Index S U (p^n) ∧ Index U (top p I) (p^ds.sum)) :
        Count (fun zs => GradedPath U zs ds) (multinomial p ds) :=
      ih e.2
    apply (cons_count (intermediate_count hp h) f).congr
    intro zs
    cases zs with
    | nil => simp [GradedPath]
    | cons Z zs =>
      rw [GradedPath]
      exact ⟨fun ⟨a,b⟩ => ⟨a.1,b⟩,fun ⟨a,b⟩ => ⟨⟨a,graded_index b⟩,b⟩⟩

/-- Count all ambient chains before tests for arbitrary prescribed drops. -/
theorem partial_normalization (hp : Prime p) {ns ds : List Nat} (sum : ns.sum = ds.sum) :
    Count (fun zs => GradedPath (bottom p (Blocks ns)) zs ds) (multinomial p ds) := by
  obtain ⟨r,_,c,l⟩ := (all_blocks hp ns).card
  cases r with
  | nil =>
    have := flags_positive hp ns.sum
    simp at l
    omega
  | cons z r =>
    have a := (c _).mp List.mem_cons_self
    apply graded_count hp
    rw [← sum,← (all_blocks hp ns).size _ a]
    exact path_index a

theorem index_allocates (hp : Prime p) {W Z : Mixed p I J}
    (h : Index W Z (p^k)) : ∃ n m, n + m = k ∧
      Index (first W) (first Z) (p^n) ∧ Index (second W) (second Z) (p^m) := by
  induction k generalizing W with
  | zero =>
    rw [one_index h]
    exact ⟨0,0,rfl,index_refl _,index_refl _⟩
  | succ k ih =>
    obtain ⟨Y,s,b⟩ := refine_step hp h
    obtain ⟨n,m,e,a,b⟩ := ih b
    rcases step_split hp s with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨n+1,m,by omega,by rw [Nat.pow_succ]; exact index_mul h₁ a,by rwa [h₂] at b⟩
    · exact ⟨n,m+1,by omega,by rwa [h₁] at a,by rw [Nat.pow_succ]; exact index_mul h₂ b⟩

theorem partial_projects (hp : Prime p) {W : Mixed p I J}
    {zs : History p (Sum I J)} {ds : List Nat} (h : GradedPath W zs ds) :
    Nested W zs ∧ ∃ xs ys, List.zipWith (· + ·) xs ys = ds ∧ xs.length = ys.length ∧
      GradedPath (first W) (zs.map first) xs ∧ GradedPath (second W) (zs.map second) ys := by
  induction zs generalizing W ds with
  | nil =>
    cases ds with
    | nil =>
      rw [GradedPath,eq_top_iff] at h
      exact ⟨trivial,[],[],rfl,rfl,h.1,h.2⟩
    | cons => simp [GradedPath] at h
  | cons Z zs ih =>
    cases ds with
    | nil => simp [GradedPath] at h
    | cons k ds =>
      rw [GradedPath] at h
      obtain ⟨n,m,e,a,b⟩ := index_allocates hp h.1
      obtain ⟨t,xs,ys,ds',len,u,v⟩ := ih h.2
      exact ⟨⟨h.1.1,t⟩,n::xs,m::ys,by rw [List.zipWith_cons_cons,e,ds'],
        by simp [len],⟨a,u⟩,⟨b,v⟩⟩

theorem empty_only (hp : Prime p) {S : Intermediate p Empty}
    {zs : History p Empty} {ds : List Nat} (h : GradedPath S zs ds) :
    ds = List.replicate zs.length 0 ∧ zs = List.replicate zs.length (bottom p Empty) := by
  have eq (X : Intermediate p Empty) : X = bottom p Empty := by
    apply ext
    intro x
    have e : x = origin := by funext i; cases i
    exact ⟨fun _ => e.symm ▸ (bottom p Empty).zero,fun _ => e.symm ▸ X.zero⟩
  induction zs generalizing S ds with
  | nil =>
    cases ds <;> simp_all [GradedPath]
  | cons Z zs ih =>
    cases ds with
    | nil => simp [GradedPath] at h
    | cons d ds =>
      rw [GradedPath] at h
      obtain ⟨ed,ez⟩ := ih h.2
      have idx := h.1
      rw [eq S,eq Z] at idx
      have count := index_unique idx (index_refl _)
      have hd : d = 0 := by
        by_cases e : 0 < d
        · have := Nat.pow_lt_pow_right hp.1 e
          rw [Nat.pow_zero] at this
          omega
        · omega
      rw [List.length_cons,List.replicate_succ,List.replicate_succ]
      exact ⟨by rw [ed,hd],by rw [eq Z]; exact congrArg (List.cons _) ez⟩

theorem allocation_exists (hp : Prime p) {ns ds : List Nat} {zs : History p (Blocks ns)}
    (h : GradedPath (bottom p _) zs ds) :
    ∃ t, ∃ D : Allocation p ns ds t, realizes D zs := by
  induction ns generalizing ds with
  | nil =>
    obtain ⟨ed,ez⟩ := empty_only hp h
    subst ds
    exact ⟨_,.nil _,ez⟩
  | cons n ns ih =>
    obtain ⟨t,xs,ys,e,l,ha,hb⟩ :=
      partial_projects hp (W:=bottom p (Sum (Coord n) (Blocks ns))) h
    rw [first_bottom] at ha
    rw [second_bottom] at hb
    obtain ⟨k,D,hD⟩ := ih hb
    subst ds
    exact ⟨_,.cons ha l D,⟨t,rfl,hD⟩⟩

end Refinement

end LatticeFiltration.PrimeFlags
