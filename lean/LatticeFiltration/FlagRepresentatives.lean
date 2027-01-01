import LatticeFiltration.AdaptiveFlags
import LatticeFiltration.PrimeFlags

/-!
CCXXIX §5 and CCXXX §6. The ascending lists of prime-index subgroups
and the descending kernels used by the adaptive matrix construction give
the same outcomes. Normalize a flag one pivot at a time without assuming
an adapted basis, a dimension count, or transitivity.
-/

namespace LatticeFiltration.FlagRepresentatives
open Lean.Grind AdaptiveFlags

variable {p n : Nat} [NeZero p]

theorem scalar_inverse (hp : PrimeFlags.Prime p) (a : Fin p) (ha : a ≠ 0) :
    ∃ b : Fin p, b * a = 1 := by
  have cop : p.Coprime a.val := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.val) with h | h
    · exact Nat.coprime_iff_gcd_eq_one.mpr h
    have d := Nat.gcd_dvd_right p a.val
    rw [h] at d
    have hz : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have := Nat.le_of_dvd (by omega) d
    omega
  have inj : Function.Injective (fun b : Fin p => b*a) := by
    intro x y he
    have e : (x-y)*a = 0 := by grind
    have em := congrArg Fin.val e
    rw [Fin.val_mul,Fin.val_zero] at em
    have d := cop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero em)
    have ez : x-y = 0 := by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (x-y).isLt).symm.trans (Nat.mod_eq_zero_of_dvd d)
    grind
  let l := (List.finRange p).map (fun b : Fin p => b*a)
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange p).imp (fun ne eq => ne (inj eq))
  have mem : 1 ∈ l := by
    apply Classical.byContradiction
    intro out
    have nd' := List.nodup_cons.mpr (And.intro out nd)
    have le := nd'.length_le_of_subset (l₂ := List.finRange p)
      (fun {_} _ => List.mem_finRange _)
    simp [l] at le
    omega
  obtain ⟨b,_,h⟩ := List.mem_map.mp mem
  exact ⟨b,h⟩

section Swap
variable {K : Type} [CommRing K] (i j : Fin n)

def exchange (x : Vec K n) : Vec K n := axpy x (x i - x j) (diff (axis j) (axis i))

theorem exchange_right (x : Vec K n) : exchange i j x j = x i := by
  by_cases e : j = i
  · subst j; simp only [exchange,axpy,diff,axis,ite_true]; grind
  simp only [exchange,axpy,diff,axis,ite_true,ite_eq_right e]
  grind

theorem exchange_left (x : Vec K n) : exchange i j x i = x j := by
  by_cases e : i = j
  · subst j; simp only [exchange,axpy,diff,axis,ite_true]; grind
  simp only [exchange,axpy,diff,axis,ite_true,ite_eq_right e]
  grind

theorem exchange_twice (x : Vec K n) : exchange i j (exchange i j x) = x := by
  change axpy _ (exchange i j x i - exchange i j x j) _ = _
  rw [exchange_right,exchange_left]
  funext k
  unfold exchange axpy
  grind

def swapRows : GL K n where
  act := exchange i j
  dual := exchange i j
  onto x := ⟨_,exchange_twice i j x⟩
  dualOnto y := ⟨_,exchange_twice i j y⟩
  isPair x y := by
    change dot (axpy x _ _) (exchange i j y) = _
    rw [dot_axpy,dot_diff,axis_dot,axis_dot,exchange_right,exchange_left,dot_symm]
    unfold exchange
    rw [dot_axpy,dot_diff,axis_dot,axis_dot,dot_symm y x]
    grind

theorem exchange_prefix {h : Nat} (hi : i.val < h) (hj : j.val < h) (x : Vec K n) :
    (∀ k : Fin n, k.val < h → exchange i j x k = 0) ↔
    (∀ k : Fin n, k.val < h → x k = 0) := by
  have one (y : Vec K n) (hy : ∀ k : Fin n, k.val < h → y k = 0) (k : Fin n)
      (hk : k.val < h) : exchange i j y k = 0 := by
    unfold exchange axpy
    rw [hy i hi,hy j hj,hy k hk]
    grind
  exact ⟨fun g k hk => by simpa only [exchange_twice] using one _ g k hk,one x⟩

end Swap

abbrev Mat (p n : Nat) [NeZero p] := GL (Fin p) n
abbrev Space (p n : Nat) [NeZero p] := PrimeFlags.Space p (Fin n)

variable (A : Mat p n)

theorem act_zero : A.act (fun _ => 0) = fun _ => 0 := by
  have e := A.sub (fun _ => 0) (fun _ => 0)
  rw [show diff (fun _ => 0) (fun _ => 0) = (fun _ : Fin n => (0 : Fin p))
    by funext i; unfold diff; grind] at e
  rw [e]
  funext i
  unfold diff
  grind

def kernel (h : Nat) : Space p n where
  mem := residual A h
  zero i _ := congrFun (act_zero A) i
  closed := by
    intro x y hx hy c i hi
    rw [show (fun j => x j - c * y j) = axpy x (-c) y by funext j; unfold axpy; grind,
      A.linear]
    unfold axpy
    rw [hx i hi,hy i hi]
    grind

theorem kernel_empty (h : Nat) (le : n ≤ h) :
    kernel A h = PrimeFlags.trivialSpace p (Fin n) := by
  apply PrimeFlags.space_ext
  intro x
  constructor
  · intro hx
    apply A.injective
    rw [act_zero]
    funext i
    exact hx i (by change i.val < h; omega)
  intro hx
  change x = (fun _ => 0) at hx
  rw [hx]
  exact (kernel A h).zero

theorem kernel_full : kernel A 0 = PrimeFlags.full p (Fin n) := by
  apply PrimeFlags.space_ext
  exact fun _ => ⟨fun _ => trivial,fun _ i hi => (Nat.not_lt_zero i.val hi).elim⟩

theorem kernel_index (j : Fin n) :
    PrimeFlags.ResidueIndex (kernel A (j.val+1)) (kernel A j.val) p := by
  let vec (c : Fin p) := fun i : Fin n => if i = j then c else 0
  let rep (c : Fin p) := A.inverse.act (vec c)
  have eq (c : Fin p) : A.act (rep c) = vec c := A.act_inverse _
  refine ⟨fun x hx i hi => hx i (Nat.lt_succ_of_lt hi),
    (List.finRange p).map rep,?_,?_,?_,by simp⟩
  · intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    intro i hi
    change i.val < j.val at hi
    rw [eq]
    exact ite_eq_right (show i ≠ j by omega)
  · intro x hx
    refine ⟨rep (A.act x j),List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,?_⟩
    intro i hi
    change A.act (diff x _) i = 0
    rw [A.sub,eq]
    change i.val < j.val+1 at hi
    by_cases h : i = j
    · subst i; simp only [diff,vec,ite_true]; grind
    have z := hx i (show i.val < j.val by omega)
    simp only [diff,vec,ite_eq_right h,z]
    grind
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_finRange p)
  intro a b ne bad
  have e : A.act (diff (rep a) (rep b)) j = 0 := bad j (Nat.lt_succ_self _)
  rw [A.sub,eq,eq] at e
  simp only [diff,vec,ite_true] at e
  grind

variable {A} {S T U : Space p n}

theorem lift_index (h : PrimeFlags.ResidueIndex S T p) :
    PrimeFlags.Step (PrimeFlags.preimage S) (PrimeFlags.preimage T) := by
  apply PrimeFlags.index_image.mp
  rw [PrimeFlags.image_preimage,PrimeFlags.image_preimage]
  exact h

theorem same_extension (hp : PrimeFlags.Prime p) (h : PrimeFlags.ResidueIndex S T p)
    (k : PrimeFlags.ResidueIndex S U p) (v : Vec (Fin p) n) (hv : ¬ S.mem v)
    (ht : T.mem v) (hu : U.mem v) : T = U := by
  have move (X : Space p n) : (PrimeFlags.preimage X).mem (PrimeFlags.lift v) ↔ X.mem v := by
    simp [PrimeFlags.preimage]
  have e := PrimeFlags.step_pivot hp (lift_index h) ((move T).mpr ht) (mt (move S).mp hv)
  have f := PrimeFlags.step_pivot hp (lift_index k) ((move U).mpr hu) (mt (move S).mp hv)
  rw [← PrimeFlags.image_preimage T,← PrimeFlags.image_preimage U,← e,f]

theorem vector_outside (hp : PrimeFlags.Prime p) (h : PrimeFlags.ResidueIndex S T p) :
    ∃ x, T.mem x ∧ ¬ S.mem x := by
  obtain ⟨x,hx,out⟩ := PrimeFlags.outside hp (lift_index h)
  exact ⟨PrimeFlags.reduce p x,hx,out⟩

theorem shift_prefix (j : Fin n) (h : Nat) (hj : j.val < h)
    (d x : Vec (Fin p) n) (hd : d j = 0) :
    (∀ i : Fin n, i.val < h → shift j d (-1) x i = 0) ↔
    (∀ i : Fin n, i.val < h → x i = 0) := by
  constructor
  · intro hx i hi
    have e := hx j hj
    have t := hx i hi
    simp only [shift,axpy,hd] at e t
    grind
  intro hx i hi
  simp only [shift,axpy,hx i hi,hx j hj]
  grind

namespace Ordering
variable {B C : Mat p n} {h k : Nat}

/-- The chosen primal basis is given by the columns of the inverse
matrix. Its i-th vector evaluates the i-th dual coordinate. -/
noncomputable def col (A : Mat p n) (i : Fin n) := A.inverse.act (axis i)

theorem read_dual (A : Mat p n) (y : Vec (Fin p) n) (i : Fin n) :
    A.dual y i = dot y (col A i) := by
  rw [dot_symm,← A.isPair, col, A.act_inverse, axis_dot]

def Keeps (A B : Mat p n) (h : Nat) :=
  (∀ l, h ≤ l → kernel B l = kernel A l) ∧ ∀ i : Fin n, h ≤ i.val → col B i = col A i

theorem Keeps.refl (A : Mat p n) (h : Nat) : Keeps A A h :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Keeps.comp (ab : Keeps A B h) (bc : Keeps B C k) (le : k ≤ h) :
    Keeps A C h :=
  ⟨fun l hl => (bc.1 _ (by omega)).trans (ab.1 l hl),
    fun i hi => (bc.2 i (by omega)).trans (ab.2 i hi)⟩

theorem zero_ne_one (hp : PrimeFlags.Prime p) : (0 : Fin p) ≠ 1 := by
  intro e
  have en := congrArg Fin.val e
  change 0 = 1 % p at en
  rw [Nat.mod_eq_of_lt hp.1] at en
  omega

/-- Realize a prescribed direction while keeping the previously
chosen basis vectors, including their scalings. -/
theorem prescribe (hp : PrimeFlags.Prime p) (j : Fin n) (x : Vec (Fin p) n)
    (out : ¬ (kernel A (j.val+1)).mem x) :
    ∃ B, Keeps A B (j.val+1) ∧ ∃ c : Fin p, c ≠ 0 ∧ col B j = (fun i => c * x i) := by
  have nz : ∃ i : Fin n, i.val < j.val+1 ∧ A.act x i ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply out
    intro i hi
    exact Classical.byContradiction (fun h => no ⟨i,hi,h⟩)
  obtain ⟨i,hi,ne⟩ := nz
  let y := exchange i j (A.act x)
  have hy : y j ≠ 0 := by rw [show y j = _ from exchange_right i j (A.act x)]; exact ne
  obtain ⟨b,hb⟩ := scalar_inverse hp (y j) hy
  let d : Vec (Fin p) n := fun k => if k = j then 0 else b * y k
  have hd : d j = 0 := by simp [d]
  let B := (shear j d hd (-1)).mul ((swapRows i j).mul A)
  refine ⟨B,⟨?_,?_⟩,b,?_,?_⟩
  · intro l hl
    apply PrimeFlags.space_ext
    intro z
    exact (shift_prefix j l hl d (exchange i j (A.act z)) hd).trans
      (exchange_prefix i j (by omega) hl (A.act z))
  · intro l hl
    apply B.injective
    rw [col,B.act_inverse]
    change _ = shift j d (-1) (exchange i j (A.act (col A l)))
    rw [col,A.act_inverse]
    funext a
    simp only [shift,exchange,axpy,axis,ite_eq_right (show j ≠ l by omega),
      ite_eq_right (show i ≠ l by omega)]
    grind
  · intro e
    rw [e,Semiring.zero_mul] at hb
    exact zero_ne_one hp hb
  apply B.injective
  rw [col,B.act_inverse]
  have e : B.act x = (fun i => y j * axis j i) := by
    funext l
    change shift j d (-1) y l = _
    by_cases eq : l = j
    · subst l; simp only [axis,shift,d,axpy,ite_true]; grind
    simp only [shift,axpy,d,axis,ite_eq_right eq]
    have eq : y j * (b * y l) = y l := by
      rw [show y j * (b * y l) = (b * y j) * y l by grind,hb]
      grind
    grind
  rw [show (fun i => b * x i) = axpy (fun _ => 0) b x by funext l; unfold axpy; grind,
    B.linear,act_zero,e]
  funext l
  simp only [axpy]
  rw [← Semiring.mul_assoc,hb]
  grind

theorem scale_mem (H : Space p n) (x : Vec (Fin p) n) (hx : H.mem x) (a : Fin p) :
    H.mem (fun i => a * x i) := by
  rw [show (fun i => a * x i) = (fun i => 0 - (-a)*x i) by funext i; grind]
  exact H.closed H.zero hx _

theorem col_mem (A : Mat p n) (i : Fin n) (h : Nat) (le : h ≤ i.val) :
    (kernel A h).mem (col A i) := by
  intro l hl
  change l.val < h at hl
  rw [col,A.act_inverse]
  exact ite_eq_right (show l ≠ i by omega)

theorem col_outside (hp : PrimeFlags.Prime p) (A : Mat p n) (j : Fin n) :
    ¬ (kernel A (j.val+1)).mem (col A j) := by
  intro bad
  have eq := bad j (Nat.lt_succ_self _)
  rw [col,A.act_inverse,axis,ite_eq_left rfl] at eq
  exact zero_ne_one hp eq.symm

end Ordering

/-- Move a vector outside the current residual space to the next
coordinate by a row exchange and one invertible shear. Every previous
kernel is fixed, even when the exchanged row is not adjacent. -/
theorem move_pivot (hp : PrimeFlags.Prime p) (j : Fin n) (x : Vec (Fin p) n)
    (out : ¬ (kernel A (j.val+1)).mem x) :
    ∃ B : Mat p n, (∀ k, j.val < k → kernel B k = kernel A k) ∧ (kernel B j.val).mem x := by
  obtain ⟨B,keep,c,hc,e⟩ := Ordering.prescribe hp j x out
  obtain ⟨b,hb⟩ := scalar_inverse hp c hc
  refine ⟨B,keep.1,?_⟩
  have hit := Ordering.scale_mem _ _ (Ordering.col_mem B j _ (Nat.le_refl _)) b
  rw [e] at hit
  rwa [show (fun i => b * (c * x i)) = x by
    funext i; rw [← Semiring.mul_assoc,hb,Semiring.one_mul]] at hit

theorem release (hp : PrimeFlags.Prime p) (j : Fin n)
    (step : PrimeFlags.ResidueIndex (kernel A (j.val+1)) T p) :
    ∃ B : Mat p n, (∀ k, j.val < k → kernel B k = kernel A k) ∧ kernel B j.val = T := by
  obtain ⟨x,hx,out⟩ := vector_outside hp step
  obtain ⟨B,prev,hit⟩ := move_pivot hp j x out
  have newStep := kernel_index B j
  rw [prev _ (Nat.lt_succ_self _)] at newStep
  exact ⟨B,prev,same_extension hp newStep step x out hit hx⟩

def levels (X : Mat p n) : Nat → List (Space p n)
  | 0 => []
  | k+1 => kernel X k :: levels X k

@[simp] theorem length_levels (X : Mat p n) (h : Nat) : (levels X h).length = h := by
  induction h <;> simp [levels, *]

theorem path_levels (X : Mat p n) (h : Nat) (le : h ≤ n) :
    PrimeFlags.FlagPath (kernel X h) (levels X h) := by
  induction h with
  | zero => exact kernel_full _
  | succ h ih =>
    rw [levels,PrimeFlags.FlagPath]
    exact ⟨kernel_index X ⟨h,le⟩,ih (by omega)⟩

theorem full_zero (hp : PrimeFlags.Prime p) (h : Nat) (le : h ≤ n)
    (e : kernel A h = PrimeFlags.full p (Fin n)) : h = 0 := by
  have hp0 := hp.1
  cases h with
  | zero => rfl
  | succ h =>
    let j : Fin n := ⟨h,le⟩
    obtain ⟨x,hx⟩ := A.onto (fun _ => (⟨1,hp0⟩ : Fin p))
    have mem : (kernel A (h+1)).mem x := e.symm ▸ (show (PrimeFlags.full p (Fin n)).mem x from trivial)
    have z := mem j (Nat.lt_succ_self h)
    rw [hx] at z
    have := congrArg Fin.val z
    simp at this

/-- An arbitrary chain of prime-index subspaces from any matrix kernel
to the full space is realized by a single matrix, keeping all deeper
kernels. Its length is forced by the proof. -/
theorem adapted (hp : PrimeFlags.Prime p) (h : Nat) (le : h ≤ n)
    (l : List (Space p n)) (path : PrimeFlags.FlagPath (kernel A h) l) :
    ∃ B : Mat p n, (∀ k, h ≤ k → kernel B k = kernel A k) ∧ levels B h = l := by
  induction l generalizing A h with
  | nil =>
    rw [PrimeFlags.FlagPath] at path
    rw [full_zero hp h le path]
    exact ⟨A, fun _ _ => rfl, rfl⟩
  | cons T l ih =>
    rw [PrimeFlags.FlagPath] at path
    cases h with
    | zero =>
      obtain ⟨x,_,out⟩ := vector_outside hp path.1
      rw [kernel_full] at out
      exact False.elim (out trivial)
    | succ h =>
      have step : PrimeFlags.ResidueIndex (kernel A (h+1)) T p := path.1
      obtain ⟨B,prev,eq⟩ := release hp (⟨h,le⟩ : Fin n) step
      change kernel B h = T at eq
      obtain ⟨C,earlier,rest⟩ := ih (A:=B) h (by omega) (by rw [eq]; exact path.2)
      refine ⟨C,fun k hk => (earlier k (by omega)).trans (prev k hk),?_⟩
      rw [levels,earlier _ (Nat.le_refl h),eq,rest]

def asFlag (X : Mat p n) : PrimeFlags.CompleteFlags p (Fin n) :=
  ⟨levels X n, by
    rw [← kernel_empty X n (Nat.le_refl _)]
    exact path_levels X n (Nat.le_refl _)⟩

theorem all_flags (hp : PrimeFlags.Prime p) (F : PrimeFlags.CompleteFlags p (Fin n)) :
    ∃ X : Mat p n, asFlag X = F := by
  let A := GL.identity (Fin p) n
  have path : PrimeFlags.FlagPath (kernel A n) F.val := by
    rw [kernel_empty A _ (Nat.le_refl _)]
    exact F.property
  obtain ⟨B,_,eq⟩ := adapted hp n (Nat.le_refl _) _ path
  exact ⟨B,Subtype.ext eq⟩

theorem levels_iff (X Y : Mat p n) (h : Nat) :
    levels X h = levels Y h ↔ ∀ k, k < h → kernel X k = kernel Y k := by
  induction h with
  | zero => exact ⟨fun _ _ lt => (Nat.not_lt_zero _ lt).elim,fun _ => rfl⟩
  | succ h ih =>
    rw [levels,levels,List.cons.injEq,ih]
    constructor
    · rintro ⟨eq,old⟩ k lt
      by_cases e : k = h
      · exact e.symm ▸ eq
      exact old k (by omega)
    exact fun all => ⟨all _ (Nat.lt_succ_self _),fun k lt => all k (by omega)⟩

theorem same_flag (X Y : Mat p n) : asFlag X = asFlag Y ↔ toFlag X = toFlag Y := by
  rw [toFlag_ext]
  constructor
  · intro eq
    have l : levels X n = levels Y n := congrArg Subtype.val eq
    funext h
    change (kernel X h).mem = (kernel Y h).mem
    by_cases small : h < n
    · rw [(levels_iff _ _ _).mp l h small]
    rw [kernel_empty X h (by omega),kernel_empty Y h (by omega)]
  intro eq
  apply Subtype.ext
  apply (levels_iff X Y n).mpr
  intro k _
  exact PrimeFlags.space_ext (fun x => Iff.of_eq (congrFun (congrFun eq k) x))

abbrev Chain (p n : Nat) := PrimeFlags.Chains p (Fin n)

def chainOf (X : Mat p n) : Chain p n := PrimeFlags.toChain (asFlag X)

theorem all_chains (hp : PrimeFlags.Prime p) (L : Chain p n) :
    ∃ X : Mat p n, chainOf X = L := by
  obtain ⟨X,h⟩ := all_flags hp (PrimeFlags.toFlag L)
  exact ⟨X, by rw [chainOf,h,PrimeFlags.chain_flag_bijection.1]⟩

/-- Lists in PrimeFlags go upwards, omitting the fixed bottom. The
state after h drops has h later entries. The fixed bottom is returned
at and after the last drop. -/
def state (h : Nat) : List (PrimeFlags.Intermediate p (Fin n)) →
    PrimeFlags.Intermediate p (Fin n)
  | [] => PrimeFlags.bottom p (Fin n)
  | a::l => if l.length = h then a else state h l

def readChain (L : Chain p n) (h : Nat) : Vec (Fin p) n → Prop :=
  (PrimeFlags.image (state h L.val)).mem

theorem state_levels (X : Mat p n) (h k : Nat) :
    PrimeFlags.image (state h ((levels X k).map PrimeFlags.preimage)) =
    if h < k then kernel X h else PrimeFlags.trivialSpace p (Fin n) := by
  induction k with
  | zero => simp [levels,state]
  | succ k ih =>
    rw [levels,List.map_cons,state,List.length_map,length_levels]
    by_cases eq : k = h
    · subst k; simp
    rw [ite_eq_right eq,ih]
    by_cases lt : h < k
    · rw [ite_eq_left lt,ite_eq_left (show h < k+1 by omega)]
    rw [ite_eq_right lt,ite_eq_right (show ¬h < k+1 by omega)]

theorem read_matrix (X : Mat p n) : readChain (chainOf X) = residual X := by
  funext h
  change (PrimeFlags.image (state h ((levels X n).map PrimeFlags.preimage))).mem =
    (kernel X h).mem
  rw [state_levels]
  by_cases lt : h < n
  · rw [ite_eq_left lt]
  rw [ite_eq_right lt,kernel_empty X h (by omega)]

def observe (hp : PrimeFlags.Prime p) (L : Chain p n) : Flag (Fin p) n :=
  ⟨readChain L, by
    obtain ⟨X,rfl⟩ := all_chains hp L
    exact ⟨X,(read_matrix X).symm⟩⟩

theorem observe_matrix (hp : PrimeFlags.Prime p) (X : Mat p n) :
    observe hp (chainOf X) = toFlag X := Subtype.ext (read_matrix X)

theorem observer_bijective (hp : PrimeFlags.Prime p) :
    Function.Injective (observe (n:=n) hp) ∧ ∀ F : Flag (Fin p) n, ∃ L, observe hp L = F := by
  constructor
  · intro L M eq
    obtain ⟨X,rfl⟩ := all_chains hp L
    obtain ⟨Y,rfl⟩ := all_chains hp M
    rw [observe_matrix,observe_matrix,← same_flag] at eq
    rw [chainOf,chainOf,eq]
  intro F
  obtain ⟨X,rfl⟩ := toFlag_onto F
  exact ⟨_,observe_matrix hp X⟩

variable {d : Nat} {r : Fin d → Nat}

abbrev Tuple (p : Nat) (r : Fin d → Nat) := ∀ i, Chain p (r i)

def history (hp : PrimeFlags.Prime p) (L : Tuple p r) : Flags (Fin p) r :=
  fun i => observe hp (L i)

theorem chain_history (hp : PrimeFlags.Prime p) :
    Function.Injective (history (r:=r) hp) ∧ ∀ F : Flags (Fin p) r, ∃ L, history hp L = F := by
  constructor
  · intro L M eq
    exact funext fun i => (observer_bijective hp).1 (congrFun eq i)
  intro F
  let L : Tuple p r := fun i => Classical.choose ((observer_bijective hp).2 (F i))
  exact ⟨L,funext fun i => Classical.choose_spec ((observer_bijective hp).2 (F i))⟩

def uniform_history (hp : PrimeFlags.Prime p) (u : Uniform (Tuple p r)) :
    Uniform (Flags (Fin p) r) where
  outcomes := u.outcomes.map (history hp)
  nd := List.pairwise_map.mpr (u.nd.imp (fun ne eq => ne ((chain_history hp).1 eq)))
  all F := by
    obtain ⟨L,rfl⟩ := (chain_history hp).2 F
    exact List.mem_map.mpr ⟨L,u.all L,rfl⟩

/-- Count actual subgroup chains in all grades at a fixed interleaving.
The predicates tested are defined directly on the images modulo p of
the lattices in those lists. The ordered-slice hypotheses are geometric
inputs, and the witness criterion still has to be related to slopes. -/
theorem chain_comparison (hp : PrimeFlags.Prime p)
    (test : Fin d → Fin d → Nat → Nat → Prop)
    (primal dual : ∀ i, Family (Fin p) (r i))
    (P D : ∀ i, List (Slot (Fin p) (r i)))
    (ok : ∀ i, Compatible (P i) (D i))
    (pr : ∀ i, Assigned (P i) (primal i)) (du : ∀ i, Assigned (D i) (dual i)) :
    Nonempty (Uniform (Tuple p r)) ∧
    ∀ u : Uniform (Tuple p r),
      count u.outcomes (fun L => cubicPass test (history hp L)) ≤
      count u.outcomes (fun L => passes test primal dual (history hp L)) := by
  constructor
  · have one (i : Fin d) : Exhaustible (Chain p (r i)) :=
      (GL.finite (n:=r i) (Exhaustible.fin p)).image chainOf (all_chains hp)
    exact ((Exhaustible.fin d).pi one (fun _ => chainOf (GL.identity _ _))).uniform
  intro u
  have cmp := (mod_comparison test primal dual P D ok pr du).2 (uniform_history hp u)
  simp only [uniform_history,count,List.countP_map] at cmp
  exact cmp

end LatticeFiltration.FlagRepresentatives

namespace LatticeFiltration.FlagRepresentatives.Ordering
open Lean.Grind AdaptiveFlags

variable {p n : Nat} [NeZero p]

def below (H P : Space p n) := ∀ ⦃x⦄, H.mem x → P.mem x

def join (H U : Space p n) : Space p n where
  mem x := ∃ y, U.mem y ∧ H.mem (diff x y)
  zero := ⟨_,U.zero,by
    simp only [show diff (fun _ => 0) (fun _ => 0) = (fun _ : Fin n => (0 : Fin p))
      by funext i; simp only [diff]; grind]
    exact H.zero⟩
  closed := by
    rintro x z ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ c
    refine ⟨_,U.closed ha hb c,?_⟩
    rw [show diff (fun i => x i - c*z i) (fun i => a i - c*b i) =
      fun i => diff x a i - c * diff z b i by funext i; simp only [diff]; grind]
    exact H.closed ea eb c

theorem join_left (H U : Space p n) : below H (join H U) := by
  intro x hx
  refine ⟨_,U.zero,?_⟩
  rw [show diff x (fun _ => 0) = x by funext i; simp only [diff]; grind]
  exact hx

theorem join_right (H U : Space p n) : below U (join H U) := by
  intro x hx
  refine ⟨x,hx,?_⟩
  rw [show diff x x = (fun _ => 0) by funext i; simp only [diff]; grind]
  exact H.zero

theorem join_le {H U P : Space p n} (h : below H P) (u : below U P) : below (join H U) P := by
  rintro x ⟨y,hy,d⟩
  rw [show x = (fun i => diff x y i - (-1)*y i) by funext i; simp only [diff]; grind]
  exact P.closed (h d) (u hy) _

/-- All partial sums. Including the ambient space enables a final
empty layer if the witness family does not span. -/
inductive Partial (W : Space p n → Prop) : Space p n → Prop
  | start : Partial W (PrimeFlags.trivialSpace p (Fin n))
  | last : Partial W (PrimeFlags.full p (Fin n))
  | add {H U} : Partial W H → W U → Partial W (join H U)

/-- The three-space identity (H + U) ∩ (H + V) ⊆ H + (U ∩ V).
The reverse inclusion is automatic. -/
def Distributes (W : Space p n → Prop) : Prop :=
  ∀ H, Partial W H → ∀ U, W U → ∀ V, W V → ∀ x,
    (join H U).mem x → (join H V).mem x →
      ∃ y, U.mem y ∧ V.mem y ∧ H.mem (diff x y)

theorem minimal {A : Type} (f : A → Nat) (P : A → Prop) (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a,ha⟩ := ex
  suffices ∀ m, ∀ x, f x = m → P x → ∃ z, P z ∧ ∀ b, P b → f z ≤ f b from this _ a rfl ha
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x e hx
    by_cases small : ∃ b, P b ∧ f b < m
    · obtain ⟨b,hb,lt⟩ := small
      exact ih _ lt b rfl hb
    exact ⟨x,hx,fun b hb => Nat.le_of_not_gt (fun lt => small ⟨b,hb,by omega⟩)⟩

variable {W : Space p n → Prop} {H P : Space p n}

def Adjacent (W : Space p n → Prop) (H P : Space p n) : Prop :=
  ∀ U, W U → below U P → ¬ below U H → join H U = P

/-- Choose a minimal strict enlargement among partial sums. At that
enlargement H is a maximal proper partial sum. -/
theorem next_layer (h : Partial W H) (proper : H ≠ PrimeFlags.full p (Fin n)) :
    ∃ P, Partial W P ∧ below H P ∧ P ≠ H ∧ Adjacent W H P := by
  classical
  have v : Exhaustible (Vec (Fin p) n) :=
    (Exhaustible.fin n).pi (fun _ => Exhaustible.fin p) (fun _ => 0)
  obtain ⟨u⟩ := v.uniform
  let members (X : Space p n) := u.outcomes.filter (fun x => decide (X.mem x))
  have mem (X : Space p n) (x) : x ∈ members X ↔ X.mem x := by simp [members,u.all]
  let bigger (X : Space p n) := Partial W X ∧ below H X ∧ X ≠ H
  have ex : ∃ X, bigger X := ⟨_,.last,fun _ _ => trivial,Ne.symm proper⟩
  obtain ⟨P,⟨hp,incl,diff⟩,small⟩ := minimal (fun X => (members X).length) bigger ex
  refine ⟨P,hp,incl,diff,?_⟩
  intro U hu sub out
  let J := join H U
  have le : below J P := join_le incl sub
  have ne : J ≠ H := fun eq => out (eq ▸ (show below U J from join_right H U))
  have len := small J ⟨.add h hu,join_left _ _,ne⟩
  apply PrimeFlags.space_ext
  intro x
  refine ⟨fun hx => le hx,fun hx => ?_⟩
  apply Classical.byContradiction
  intro bad
  have nd : (members J).Nodup := List.filter_sublist.nodup u.nd
  have nd' := List.nodup_cons.mpr (And.intro (mt (mem J x).mp bad) nd)
  have ss : x :: members J ⊆ members P := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (mem P _).mpr hx
    exact (mem P _).mpr (le ((mem J _).mp hy))
  have := nd'.length_le_of_subset ss
  simp only [List.length_cons] at this
  omega

private theorem grow (hp : PrimeFlags.Prime p) (inside : below H P) (ne : P ≠ H) :
    ∃ T : Space p n, PrimeFlags.ResidueIndex H T p ∧ below T P := by
  have ex : ∃ x, P.mem x ∧ ¬ H.mem x := by
    apply Classical.byContradiction
    intro no
    apply ne
    exact PrimeFlags.space_ext fun x =>
      ⟨fun hx => Classical.byContradiction (fun g => no ⟨x,hx,g⟩),fun hx => inside hx⟩
  obtain ⟨x,hx,out⟩ := ex
  have move (X : Space p n) (y : Vec (Fin p) n) :
      (PrimeFlags.preimage X).mem (PrimeFlags.lift y) ↔ X.mem y := by
    simp [PrimeFlags.preimage]
  let T := PrimeFlags.adjoin (PrimeFlags.preimage H) (PrimeFlags.lift x)
  have st : PrimeFlags.Step (PrimeFlags.preimage H) T :=
    PrimeFlags.adjoin_step hp (mt (move _ _).mp out)
  have sub : PrimeFlags.Incl T (PrimeFlags.preimage P) :=
    PrimeFlags.adjoin_le (fun _ hz => inside hz) ((move _ _).mpr hx)
  refine ⟨PrimeFlags.image T,?_,?_⟩
  · have eq := PrimeFlags.index_image.mpr st
    rw [PrimeFlags.image_preimage] at eq
    exact eq
  intro y hy
  exact (move P y).mp (sub ((PrimeFlags.reduce_mem T _).mp (by rwa [PrimeFlags.reduce_lift])))

theorem extend (hp : PrimeFlags.Prime p) (h : Nat) (le : h ≤ n)
    (A : Mat p n) (inside : below (kernel A h) P) :
    ∃ B : Mat p n, ∃ k, k ≤ h ∧ kernel B k = P ∧ ∀ l, h ≤ l → kernel B l = kernel A l := by
  induction h generalizing A with
  | zero =>
    rw [kernel_full] at inside
    exact ⟨A,0,Nat.le_refl _,by
      rw [kernel_full]
      exact PrimeFlags.space_ext (fun _ => ⟨fun h => inside h,fun _ => trivial⟩),
      fun _ _ => rfl⟩
  | succ h ih =>
    by_cases ne : P = kernel A (h+1)
    · exact ⟨A,_,Nat.le_refl _,ne.symm,fun _ _ => rfl⟩
    obtain ⟨T,step,sub⟩ := grow hp inside ne
    obtain ⟨B,prev,eq⟩ := release hp (⟨h,le⟩ : Fin n) step
    change kernel B h = T at eq
    obtain ⟨C,k,hk,endEq,prev'⟩ := ih (by omega) B (by rw [eq]; exact sub)
    exact ⟨C,k,by omega,endEq,fun l hl => (prev' l (by omega)).trans (prev l hl)⟩

def Active (W : Space p n → Prop) (H P U : Space p n) : Prop :=
  W U ∧ below U P ∧ ¬ below U H

def slice (B : Mat p n) (j : Fin n) (U : Space p n) (v : Vec (Fin p) n) :=
  v j = 1 ∧ U.mem (B.inverse.act v)

private theorem shared (dist : Distributes W) (low : Partial W H) (adj : Adjacent W H P)
    (B : Mat p n) (h : Nat) (j : Fin n) (lt : j.val < h)
    (e : kernel B h = H) (f : kernel B j.val = P)
    (U V : Space p n) (u : Active W H P U) (v : Active W H P V) :
    ∃ y, slice B j U y ∧ slice B j V y := by
  let x := B.inverse.act (axis j)
  have hit : P.mem x := by
    rw [← f]
    intro i hi
    change i.val < j.val at hi
    rw [show B.act x = _ from B.act_inverse _]
    exact ite_eq_right (show i ≠ j by omega)
  obtain ⟨z,hz,hz',earlier⟩ := dist H low U u.1 V v.1 x
    (by rw [adj _ u.1 u.2.1 u.2.2]; exact hit)
    (by rw [adj _ v.1 v.2.1 v.2.2]; exact hit)
  rw [← e] at earlier
  have zero := earlier j lt
  rw [B.sub, show B.act x = _ from B.act_inverse _] at zero
  simp only [diff,axis,ite_true] at zero
  have one : B.act z j = 1 := by grind
  exact ⟨B.act z,⟨one,by rw [B.inverse_act]; exact hz⟩,
    ⟨one,by rw [B.inverse_act]; exact hz'⟩⟩

def Reserved (W : Space p n → Prop) (H : Space p n) (B : Mat p n)
    (L : List (Slot (Fin p) n)) : Prop :=
  ∀ U, W U → ¬ below U H → ∃ s ∈ L, s.family (slice B s.key U)

private theorem make_order (hp : PrimeFlags.Prime p) (dist : Distributes W)
    (h : Nat) (le : h ≤ n) (A : Mat p n) (low : Partial W (kernel A h)) :
    ∃ B : Mat p n, ∃ L : List (Slot (Fin p) n),
      (∀ k, h ≤ k → kernel B k = kernel A k) ∧
      Triangular L ∧ (∀ s ∈ L, s.key.val < h) ∧ Reserved W (kernel A h) B L := by
  induction h using Nat.strongRecOn generalizing A with
  | ind h ih =>
    let H := kernel A h
    by_cases full : H = PrimeFlags.full p (Fin n)
    · refine ⟨A,[],fun _ _ => rfl,by simp [Triangular],by simp,?_⟩
      intro U _ out
      exact (out (by rw [show kernel A h = _ from full]; exact fun _ _ => trivial)).elim
    obtain ⟨P,partialP,inc,ne,adj⟩ := next_layer low full
    obtain ⟨C,k,hk,endEq,prev⟩ := extend hp h le A inc
    have lt : k < h := by
      have neq : k ≠ h := by
        intro e
        subst k
        exact ne (endEq.symm.trans (prev _ (Nat.le_refl _)))
      omega
    obtain ⟨B,L,keep,tri,small,old⟩ :=
      ih k lt (by omega) C (by rw [endEq]; exact partialP)
    have preserve : ∀ a, h ≤ a → kernel B a = kernel A a :=
      fun a ha => (keep a (by omega)).trans (prev a ha)
    rw [endEq] at old
    have kernelP := (keep k (Nat.le_refl k)).trans endEq
    by_cases empty : ¬ ∃ U, Active W H P U
    · refine ⟨B,L,preserve,tri,fun s hs => Nat.lt_trans (small s hs) lt,?_⟩
      intro U hu out
      exact old U hu (fun sub => empty ⟨U,hu,sub,out⟩)
    let j : Fin n := ⟨k,by omega⟩
    let s : Slot (Fin p) n := {
      key := j
      family := fun S => ∃ U, Active W H P U ∧ S = slice B j U
      nonempty := by
        obtain ⟨U,hu⟩ := Classical.byContradiction empty
        exact ⟨_,U,hu,rfl⟩
      normalized := by
        rintro _ ⟨U,_,rfl⟩ x hx
        exact hx.1
      overlap := by
        rintro _ ⟨U,hu,rfl⟩ _ ⟨V,hv,rfl⟩
        exact shared dist low adj B h j lt (preserve _ (Nat.le_refl _)) kernelP U V hu hv
    }
    refine ⟨B,L ++ [s],preserve,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨tri,by simp,?_⟩
      intro t ht r hr
      rw [List.mem_singleton.mp hr]
      have hkey := small t ht
      refine ⟨show j ≠ t.key from Fin.ne_of_val_ne (by change k ≠ _; omega),?_⟩
      rintro x ⟨_,⟨U,hu,rfl⟩,hx⟩
      have mem : P.mem (B.inverse.act x) := hu.2.1 hx.2
      rw [← kernelP] at mem
      simpa only [B.act_inverse] using mem t.key hkey
    · intro t ht
      rcases List.mem_append.mp ht with left | right
      · exact Nat.lt_trans (small t left) lt
      rw [List.mem_singleton.mp right]
      exact lt
    intro U hu out
    by_cases sub : below U P
    · exact ⟨s,List.mem_append_right _ (by simp),U,⟨hu,sub,out⟩,rfl⟩
    obtain ⟨t,ht,eq⟩ := old U hu sub
    exact ⟨t,List.mem_append_left _ ht,eq⟩

/-- The witness sets in the coordinates determined by B. -/
def transport (W : Space p n → Prop) (B : Mat p n) : Family (Fin p) n :=
  fun V => ∃ U, W U ∧ V = fun x => U.mem (B.inverse.act x)

/-- Existence of the one-sided order in CCXXX §6, including a matrix
realizing the coordinate system. The input is a triple identity on
actual subspaces and nonzeroness of the individual witnesses. -/
theorem one_sided_order (hp : PrimeFlags.Prime p) (dist : Distributes W)
    (nz : ∀ U, W U → ¬ below U (PrimeFlags.trivialSpace p (Fin n))) :
    ∃ B : Mat p n, ∃ L, Triangular L ∧ Assigned L (transport W B) := by
  let A := GL.identity (Fin p) n
  have zero := kernel_empty A n (Nat.le_refl _)
  obtain ⟨B,L,_,tri,_,reserved⟩ := make_order hp dist n (Nat.le_refl _) A (by
    rw [zero]; exact .start)
  refine ⟨B,L,tri,?_⟩
  rintro _ ⟨U,hu,rfl⟩
  obtain ⟨s,hs,sliceOk⟩ := reserved U hu (by rw [zero]; exact nz U hu)
  exact ⟨s,hs,_,sliceOk,fun _ hx => hx.2⟩

def raw (W : Space p n → Prop) : Family (Fin p) n :=
  fun V => ∃ U, W U ∧ V = U.mem

theorem one_sided_change (hp : PrimeFlags.Prime p) (dist : Distributes W)
    (nz : ∀ U, W U → ¬ below U (PrimeFlags.trivialSpace p (Fin n))) (R : Rows n) :
    ∃ c : Change (Mat p n), ∀ A h, h ≤ n →
      Hit (raw W) (Kills R A h) → Hit (coordinates (Fin p) n) (Kills R (c.run A) h) := by
  obtain ⟨B,L,tri,assigned⟩ := one_sided_order hp dist nz
  refine ⟨B.inverse.translate.seq (sweep R L),?_⟩
  rintro A h hn ⟨_,⟨U,hu,rfl⟩,hit⟩
  obtain ⟨s,hs,S,hS,inc⟩ := assigned _ ⟨U,hu,rfl⟩
  exact coordinate_hit _ s.key (sweep_hit R L (A.mul B.inverse) tri s hs S hS h hn
    (fun x hx => hit _ (inc x hx)))

def Nonzero (W : Space p n → Prop) :=
  ∀ U, W U → ¬ below U (PrimeFlags.trivialSpace p (Fin n))

def Joint (W D : Space p n → Prop) (c : Change (Mat p n)) : Prop :=
  ∀ A h, h ≤ n →
    (Hit (raw W) (residual A h) → Hit (coordinates (Fin p) n) (residual (c.run A) h)) ∧
    (Hit (raw D) (annihilator (residual A h)) →
      Hit (coordinates (Fin p) n) (annihilator (residual (c.run A) h)))

theorem one_side (hp : PrimeFlags.Prime p) {D : Space p n → Prop}
    (pr : Distributes W ∧ Nonzero W) (du : Distributes D ∧ Nonzero D)
    (exclusive : (∀ U, ¬ W U) ∨ (∀ U, ¬ D U)) :
    ∃ c, Joint W D c := by
  rcases exclusive with empty | empty
  · obtain ⟨c,ok⟩ := one_sided_change hp du.1 du.2 (back n)
    refine ⟨(swap (Fin p) n).seq (c.seq (swap (Fin p) n)),?_⟩
    intro A h hn
    constructor
    · rintro ⟨_,⟨U,hu,_⟩,_⟩
      exact (empty U hu).elim
    rintro ⟨U,hu,bad⟩
    obtain ⟨V,hv,hit⟩ := ok A.flip (n-h) (by omega)
      ⟨U,hu,fun x hx => (suffix_iff A h hn x).mpr (bad x hx)⟩
    exact ⟨V,hv,fun x hx => (suffix_iff (c.run A.flip).flip h hn x).mp (hit x hx)⟩
  obtain ⟨c,ok⟩ := one_sided_change hp pr.1 pr.2 (front n)
  refine ⟨c,?_⟩
  intro A h hn
  refine ⟨ok A h hn,?_⟩
  rintro ⟨_,⟨U,hu,_⟩,_⟩
  exact (empty U hu).elim

variable {d : Nat} {r : Fin d → Nat}

theorem count_joint (hp : PrimeFlags.Prime p)
    (test : Fin d → Fin d → Nat → Nat → Prop)
    (W D : ∀ i, Space p (r i) → Prop)
    (joint : ∀ i, ∃ c, Joint (W i) (D i) c) (u : Uniform (Tuple p r)) :
    count u.outcomes (fun L => cubicPass test (history hp L)) ≤
    count u.outcomes (fun L =>
      passes test (fun i => raw (W i)) (fun i => raw (D i)) (history hp L)) := by
  let c i := Classical.choose (joint i)
  have covers (i) : Joint (W i) (D i) (c i) := Classical.choose_spec (joint i)
  let t := productChange c
  let good := passes test (fun i => raw (W i)) (fun i => raw (D i))
  have lift (A : Matrices (Fin p) r) :
      cubicPass test (forget (t.run A)) → good (forget A) := by
    intro safe i j a b selected ha hb bad
    exact safe i j a b selected ha hb
      ⟨(covers i (A i) a ha).2 bad.1,(covers j (A j) b hb).1 bad.2⟩
  let v := uniform_history hp u
  have mats : Exhaustible (Matrices (Fin p) r) :=
    (Exhaustible.fin d).pi (fun i => GL.finite (n := r i) (Exhaustible.fin p))
      (fun _ => GL.identity _ _)
  obtain ⟨w⟩ := mats.uniform
  obtain ⟨m,hm,fibers⟩ := equal_fibers w
  have cmp : count v.outcomes (cubicPass test) ≤ count v.outcomes good := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← lift_count w.outcomes v forget m fibers,← lift_count w.outcomes v forget m fibers,
      ← invariant t w (fun X => cubicPass test (forget X))]
    exact count_mono _ lift
  simp only [v,uniform_history,count,List.countP_map] at cmp
  exact cmp

/-- Uniform comparison for any collection of cuts with at most one
participating side in each grade, including every individual cut.
No slot order, coordinate system or comparison map is supplied. -/
theorem one_sided_chains (hp : PrimeFlags.Prime p)
    (test : Fin d → Fin d → Nat → Nat → Prop)
    (W D : ∀ i, Space p (r i) → Prop)
    (pr : ∀ i, Distributes (W i) ∧ Nonzero (W i))
    (du : ∀ i, Distributes (D i) ∧ Nonzero (D i))
    (exclusive : ∀ i, (∀ U, ¬ W i U) ∨ (∀ U, ¬ D i U))
    (u : Uniform (Tuple p r)) :
    count u.outcomes (fun L => cubicPass test (history hp L)) ≤
    count u.outcomes (fun L =>
      passes test (fun i => raw (W i)) (fun i => raw (D i)) (history hp L)) :=
  count_joint hp test W D (fun i => one_side hp (pr i) (du i) (exclusive i)) u

end LatticeFiltration.FlagRepresentatives.Ordering

namespace LatticeFiltration.FlagRepresentatives.Ordering
open Lean.Grind AdaptiveFlags

variable {p n : Nat} [NeZero p] {H P U V E : Space p n} {W D : Space p n → Prop}

def meet (H P : Space p n) : Space p n where
  mem x := H.mem x ∧ P.mem x
  zero := ⟨H.zero,P.zero⟩
  closed := fun hx hy k => ⟨H.closed hx.1 hy.1 k,P.closed hx.2 hy.2 k⟩

def orth (H : Space p n) : Space p n where
  mem y := ∀ x, H.mem x → dot y x = 0
  zero := by
    intro x _
    have h := dot_diff x x x
    rw [show diff x x = (fun _ => 0) by funext i; simp only [diff]; grind] at h
    grind
  closed := by
    intro x y hx hy c z hz
    rw [show (fun j => x j - c * y j) = axpy x (-c) y by funext j; unfold axpy; grind,
      dot_axpy, hx z hz,hy z hz]
    grind

theorem minus_mem (hx : H.mem x) (hy : H.mem y) : H.mem (diff x y) := by
  rw [show diff x y = (fun j => x j - 1 * y j) by funext j; unfold diff; grind]
  exact H.closed hx hy 1

/-- Dual separation by an actual coordinate form after completing H. -/
theorem separate (hp : PrimeFlags.Prime p) {x : Vec (Fin p) n} (out : ¬ H.mem x) :
    ∃ y, (orth H).mem y ∧ dot y x ≠ 0 := by
  let A := GL.identity (Fin p) n
  have inside : below (kernel A n) H := by
    rw [kernel_empty _ _ (Nat.le_refl _)]
    intro x hx
    rw [show x = _ from (show x = (fun _ => 0) from hx)]
    exact H.zero
  obtain ⟨B,h,_,eq,_⟩ := extend hp n (Nat.le_refl _) A inside
  rw [← eq] at out ⊢
  have nz : ∃ i : Fin n, i.val < h ∧ B.act x i ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply out
    intro i hi
    exact Classical.byContradiction (fun g => no ⟨i,hi,g⟩)
  obtain ⟨i,hi,ne⟩ := nz
  obtain ⟨y,hy⟩ := B.dualOnto (axis i)
  have e (v) : dot y v = B.act v i := by
    rw [dot_symm,← B.isPair,hy,dot_axis]
  exact ⟨y,fun v hv => (e _).trans (hv i hi),by rwa [e]⟩

theorem double_orth (hp : PrimeFlags.Prime p) (H : Space p n) : orth (orth H) = H := by
  apply PrimeFlags.space_ext
  intro x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro out
    obtain ⟨y,hy,ne⟩ := separate hp out
    exact ne ((dot_symm _ _).trans (hx y hy))
  exact fun hx y hy => (dot_symm _ _).trans (hy x hx)

def Apart (E H : Space p n) : Prop :=
  ∀ y, E.mem y → (orth H).mem y → y = (fun _ => 0)

theorem supplement (hp : PrimeFlags.Prime p) (apart : Apart E H) (x : Vec (Fin p) n) :
    (join H (orth E)).mem x := by
  apply Classical.byContradiction
  intro out
  obtain ⟨y,hy,ne⟩ := separate hp out
  have e : (orth (orth E)).mem y := fun z hz => hy z (join_right _ _ hz)
  rw [double_orth hp] at e
  have zero := apart y e (fun z hz => hy z (join_left _ _ hz))
  rw [zero] at ne
  exact ne ((orth (PrimeFlags.full p (Fin n))).zero x trivial)

inductive SumOf (W : Space p n → Prop) : Space p n → Prop
  | start : SumOf W (PrimeFlags.trivialSpace p (Fin n))
  | add {H U : Space p n} : SumOf W H → W U → SumOf W (join H U)

theorem sum_all (W : Space p n → Prop) : ∃ S, SumOf W S ∧ ∀ U, W U → below U S := by
  classical
  have v : Exhaustible (Vec (Fin p) n) :=
    (Exhaustible.fin n).pi (fun _ => Exhaustible.fin p) (fun _ => 0)
  obtain ⟨u⟩ := v.uniform
  let ignored (X : Space p n) := u.outcomes.filter (fun x => decide (¬ X.mem x))
  have mem (X : Space p n) (x) : x ∈ ignored X ↔ ¬ X.mem x := by simp [ignored,u.all]
  obtain ⟨S,hs,small⟩ := minimal (fun X => (ignored X).length) (SumOf W) ⟨_,.start⟩
  refine ⟨S,hs,?_⟩
  intro U hu x hx
  apply Classical.byContradiction
  intro out
  let J := join S U
  have len := small J (.add hs hu)
  have nd : (ignored J).Nodup := List.filter_sublist.nodup u.nd
  have absent : x ∉ ignored J := fun h => (mem J x).mp h (join_right _ _ hx)
  have nd' := List.nodup_cons.mpr (And.intro absent nd)
  have ss : x :: ignored J ⊆ ignored S := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (mem S _).mpr out
    exact (mem S _).mpr (fun g => (mem J _).mp hy (join_left _ _ g))
  have := nd'.length_le_of_subset ss
  simp only [List.length_cons] at this
  omega

/-- The sum-intersection identities used from four-space adaptation.
Each instance involves at most four spaces: one primal partial sum and
three dual ones, or three primal sums and a dual annihilator. -/
structure Incidence (W D : Space p n → Prop) : Prop where
  split : ∀ H, Partial W H → ∀ A, SumOf D A → ∀ B, D B → ∀ x,
    (join A B).mem x → (orth H).mem x → (join (meet A (orth H)) (meet B (orth H))).mem x
  primal : ∀ H, Partial W H → ∀ U, W U → ∀ V, W V → ∀ E, SumOf D E → ∀ x,
    (join H U).mem x → (join H V).mem x → (join H (orth E)).mem x →
      ∃ y, U.mem y ∧ V.mem y ∧ (orth E).mem y ∧ H.mem (diff x y)
  dual : ∀ H, Partial W H → ∀ S, SumOf D S → ∀ U, D U → ∀ V, D V → ∀ x,
    (join S U).mem x → (join S V).mem x → (orth H).mem x →
      ∃ y, U.mem y ∧ V.mem y ∧ (orth H).mem y ∧ S.mem (diff x y)

def prior (D : Space p n → Prop) (H : Space p n) (U : Space p n) := D U ∧ Apart U H

theorem prior_disjoint (data : Incidence W D) (hw : Partial W H)
    (earlier : SumOf (prior D H) E) : SumOf D E ∧ Apart E H := by
  induction earlier with
  | start => exact ⟨.start,fun _ e _ => e⟩
  | @add A B _ hb ih =>
    refine ⟨.add ih.1 hb.1,?_⟩
    intro x hx ha
    obtain ⟨y,hy,hd⟩ := data.split H hw A ih.1 B hb.1 x hx ha
    have d := ih.2 _ hd.1 hd.2
    rw [hb.2 _ hy.1 hy.2] at d
    rwa [show diff x (fun _ => 0) = x by funext i; simp only [diff]; grind] at d

/-- All earlier dual groups can be protected simultaneously. Every
pair in this primal layer still projects onto the entire layer inside
their common kernel. -/
theorem protected_lifts (hp : PrimeFlags.Prime p) (data : Incidence W D)
    (hw : Partial W H) (adj : Adjacent W H P) :
    ∃ E, SumOf D E ∧ (∀ U, prior D H U → below U E) ∧ Apart E H ∧
      (∀ x, (join H (orth E)).mem x) ∧
      ∀ U, Active W H P U → ∀ V, Active W H P V → ∀ x, P.mem x →
        ∃ y, U.mem y ∧ V.mem y ∧ (orth E).mem y ∧ H.mem (diff x y) := by
  obtain ⟨E,he,all⟩ := sum_all (prior D H)
  obtain ⟨sum,apart⟩ := prior_disjoint data hw he
  refine ⟨E,sum,all,apart,supplement hp apart,?_⟩
  intro U hu V hv x hx
  exact data.primal H hw U hu.1 V hv.1 E sum x
    (by rw [adj U hu.1 hu.2.1 hu.2.2]; exact hx)
    (by rw [adj V hv.1 hv.2.1 hv.2.2]; exact hx)
    (supplement hp apart x)

def reduced (D : Space p n → Prop) (H P : Space p n) (S : Space p n) : Prop :=
  ∃ U, D U ∧ ¬ Apart U H ∧ Apart U P ∧ S = meet U (orth H)

/-- Sums of shrunk witnesses are intersections of original sums with
the annihilator. Their restrictions to the layer lose no dimension. -/
theorem reduced_sums (data : Incidence W D) (hw : Partial W H) (pw : Partial W P)
    (total : SumOf (reduced D H P) E) :
    ∃ S, SumOf D S ∧ Apart S P ∧ E = meet S (orth H) := by
  induction total with
  | start =>
    refine ⟨_,.start,fun _ e _ => e,?_⟩
    apply PrimeFlags.space_ext
    intro x
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    rw [show x = (fun _ => 0) from h]
    exact (orth H).zero
  | @add A B _ hb ih =>
    obtain ⟨U,hu,_,apart,rfl⟩ := hb
    obtain ⟨S,hs,clear,rfl⟩ := ih
    refine ⟨join S U,.add hs hu,?_,?_⟩
    · intro x hx ha
      obtain ⟨y,hy,hd⟩ := data.split P pw S hs U hu x hx ha
      have d := clear _ hd.1 hd.2
      rw [apart _ hy.1 hy.2] at d
      rwa [show diff x (fun _ => 0) = x by funext i; simp only [diff]; grind] at d
    apply PrimeFlags.space_ext
    intro x
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨⟨y,hy.1,hd.1⟩,
        join_le (H := meet S (orth H)) (U := meet U (orth H)) (P := orth H)
          (fun _ h => h.2) (fun _ h => h.2) ⟨y,hy,hd⟩⟩
    intro hx
    exact data.split H hw S hs U hu x hx.1 hx.2

private theorem sum_or_full (h : Partial D E) : SumOf D E ∨ E = PrimeFlags.full p (Fin n) := by
  induction h with
  | start => exact .inl .start
  | last => exact .inr rfl
  | @add A B _ hb ih =>
    rcases ih with g | g
    · exact .inl (.add g hb)
    rw [g]
    exact .inr (PrimeFlags.space_ext fun _ => ⟨fun _ => trivial,fun hx => join_left _ _ hx⟩)

theorem reduced_distributes (data : Incidence W D) (hw : Partial W H) (pw : Partial W P) :
    Distributes (reduced D H P) ∧ Nonzero (reduced D H P) := by
  constructor
  · rintro E he _ ⟨U,hu,_,_,rfl⟩ _ ⟨V,hv,_,_,rfl⟩ x xu xv
    rcases sum_or_full he with he | he
    · obtain ⟨S,hs,_,rfl⟩ := reduced_sums data hw pw he
      obtain ⟨u,eu,du⟩ := xu
      obtain ⟨v,ev,dv⟩ := xv
      have hx : (orth H).mem x :=
        join_le (H := meet S (orth H)) (U := meet U (orth H)) (P := orth H)
          (fun _ h => h.2) (fun _ h => h.2) ⟨u,eu,du⟩
      obtain ⟨y,yu,yv,ya,ys⟩ :=
        data.dual H hw S hs U hu V hv x ⟨u,eu.1,du.1⟩ ⟨v,ev.1,dv.1⟩ hx
      exact ⟨y,⟨yu,ya⟩,⟨yv,ya⟩,ys,minus_mem hx ya⟩
    rw [he]
    exact ⟨_,(meet U (orth H)).zero,(meet V (orth H)).zero,trivial⟩
  rintro _ ⟨U,_,out,_,rfl⟩ sub
  exact out (fun _ hu hx => sub ⟨hu,hx⟩)

/-- The dual one-sided construction applies after the layer shrink.
The coordinate system in this conclusion is local to this layer. -/
theorem reduced_order (hp : PrimeFlags.Prime p) (data : Incidence W D)
    (hw : Partial W H) (pw : Partial W P) :
    ∃ B : Mat p n, ∃ L, Triangular L ∧ Assigned L (transport (reduced D H P) B) := by
  obtain ⟨d,nz⟩ := reduced_distributes data hw pw
  exact one_sided_order hp d nz

end LatticeFiltration.FlagRepresentatives.Ordering

namespace LatticeFiltration.FlagRepresentatives

open AdaptiveFlags

variable {p d : Nat} [NeZero p] {r : Fin d → Nat}

/-- Count the original ambient subgroup paths, allowing the entire test
schedule to depend on the deletion word. This recombines the comparison
over all tuples and all interleavings. -/
theorem ambient_comparison (hp : PrimeFlags.Prime p)
    (test : List Nat → Fin d → Fin d → Nat → Nat → Prop)
    (primal dual : ∀ i, Family (Fin p) (r i))
    (P D : ∀ i, List (Slot (Fin p) (r i)))
    (ok : ∀ i, Compatible (P i) (D i))
    (pr : ∀ i, Assigned (P i) (primal i)) (du : ∀ i, Assigned (D i) (dual i)) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => cubicPass (test w.reverse) (history hp L)))
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => passes (test w.reverse) primal dual (history hp L))) := by
  classical
  apply PrimeFlags.recombine
  intro w _
  obtain ⟨⟨u⟩,le⟩ := chain_comparison hp (test w.reverse) primal dual P D ok pr du
  exact ⟨_,_, PrimeFlags.count_predicate u.outcomes u.nd u.all _,
    PrimeFlags.count_predicate u.outcomes u.nd u.all _,le u⟩

end LatticeFiltration.FlagRepresentatives

namespace LatticeFiltration.FlagRepresentatives.Ordering
open Lean.Grind AdaptiveFlags

variable {p n : Nat} [NeZero p] {H P U V E : Space p n} {W D : Space p n → Prop}
    {A B C : Mat p n} {h k : Nat}

theorem kernel_step (B : Mat p n) (j : Fin n)
    (x : Vec (Fin p) n) :
    (kernel B j.val).mem x ↔ ∃ c : Fin p, (kernel B (j.val+1)).mem
      (fun i => x i - c * col B j i) := by
  have combine (c : Fin p) : B.act (fun i => x i - c * col B j i) =
      fun i => B.act x i - c * axis j i := by
    rw [show (fun i => x i - c * col B j i) = axpy x (-c) (col B j) by
      funext i; unfold axpy; grind, B.linear, col,B.act_inverse]
    funext l; unfold axpy; grind
  constructor
  · intro hx
    refine ⟨B.act x j,?_⟩
    intro i hi
    rw [combine]
    change i.val < j.val+1 at hi
    by_cases h : i = j
    · subst i; simp only [axis,ite_true]; grind
    dsimp only
    rw [hx i (show i.val < j.val by omega),axis,ite_eq_right h]
    grind
  rintro ⟨c,hc⟩ i hi
  change i.val < j.val at hi
  have t := hc i (Nat.lt_succ_of_lt hi)
  simp only [combine,axis,ite_eq_right (show i ≠ j by omega)] at t
  grind

theorem dot_scale (x y : Vec (Fin p) n) (a : Fin p) :
    dot (fun i => a * x i) y = a * dot x y := by
  rw [show (fun i => a * x i) = axpy (fun _ => 0) a x by funext i; unfold axpy; grind,dot_axpy]
  have z : dot (fun _ => 0) y = 0 := (orth (PrimeFlags.full p (Fin n))).zero y trivial
  rw [z]; grind

theorem sum_le (h : SumOf W E) (all : ∀ U, W U → below U P) : below E P := by
  induction h with
  | start =>
    intro x hx
    rw [show x = (fun _ => 0) from hx]
    exact P.zero
  | add _ hu ih => exact join_le ih (all _ hu)

theorem maximal_lower (nz : P ≠ PrimeFlags.trivialSpace p (Fin n)) :
    ∃ S, SumOf W S ∧ S ≠ P ∧ ∀ U, W U → ¬ below U S → join S U = P := by
  classical
  have v : Exhaustible (Vec (Fin p) n) :=
    (Exhaustible.fin n).pi (fun _ => Exhaustible.fin p) (fun _ => 0)
  obtain ⟨u⟩ := v.uniform
  let ignored (X : Space p n) := u.outcomes.filter (fun x => decide (¬ X.mem x))
  have mem (X : Space p n) (x) : x ∈ ignored X ↔ ¬ X.mem x := by simp [ignored,u.all]
  let lower X := SumOf W X ∧ X ≠ P
  obtain ⟨S,⟨hs,ne⟩,small⟩ := minimal (fun X => (ignored X).length) lower ⟨_,.start,Ne.symm nz⟩
  refine ⟨S,hs,ne,?_⟩
  intro U hu out
  apply Classical.byContradiction
  intro bad
  let J := join S U
  have len := small J ⟨.add hs hu,bad⟩
  apply out
  intro x hx
  apply Classical.byContradiction
  intro absent
  have nd : (ignored J).Nodup := List.filter_sublist.nodup u.nd
  have gone : x ∉ ignored J := fun h => (mem J _).mp h (join_right _ _ hx)
  have nd' := List.nodup_cons.mpr (And.intro gone nd)
  have ss : x :: ignored J ⊆ ignored S := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (mem S _).mpr absent
    exact (mem S _).mpr (fun g => (mem J _).mp hy (join_left _ _ g))
  have := nd'.length_le_of_subset ss
  simp only [List.length_cons] at this
  omega

theorem point_out {S T : Space p n} (le : below S T) (ne : S ≠ T) :
    ∃ x, T.mem x ∧ ¬ S.mem x := by
  apply Classical.byContradiction
  intro no
  exact ne (PrimeFlags.space_ext fun x =>
    ⟨fun hx => le hx,fun hx => Classical.byContradiction (fun g => no ⟨x,hx,g⟩)⟩)

theorem make_clear (hp : PrimeFlags.Prime p) (apart : Apart E H)
    (inc : below H P) {x : Vec (Fin p) n} (hx : P.mem x) :
    ∃ z, P.mem z ∧ (orth E).mem z ∧ H.mem (diff x z) := by
  obtain ⟨z,hz,rel⟩ := supplement hp apart x
  refine ⟨z,?_,hz,rel⟩
  rw [show z = diff x (diff x z) by funext i; simp only [diff]; grind]
  exact minus_mem hx (inc rel)

def orthVector (v : Vec (Fin p) n) : Space p n where
  mem y := dot y v = 0
  zero := (orth (PrimeFlags.full p (Fin n))).zero v trivial
  closed := by
    intro x y hx hy c
    rw [show (fun j => x j - c * y j) = axpy x (-c) y by funext j; unfold axpy; grind,
      dot_axpy, hx,hy]
    grind

/-- Separate a maximal proper partial sum of the remaining dual
witnesses from their total. Move the separating vector into P, then
into the annihilator of E, without changing its pairings with the sum. -/
theorem choose_vector (hp : PrimeFlags.Prime p) (inc : below H P) (ne : H ≠ P)
    (apart : Apart E H) (dist : Distributes W) (nz : Nonzero W)
    (sep : ∀ S, SumOf W S → below S (orth H) ∧ Apart S P) :
    ∃ x, P.mem x ∧ (orth E).mem x ∧ ¬ H.mem x ∧
      ∀ U, W U → ¬ below U (orthVector x) → ∀ V, W V → ¬ below V (orthVector x) →
        ∃ y, U.mem y ∧ V.mem y ∧ dot y x ≠ 0 := by
  obtain ⟨T,ht,all⟩ := sum_all W
  by_cases zero : T = PrimeFlags.trivialSpace p (Fin n)
  · obtain ⟨z,hz,out⟩ := point_out inc ne
    obtain ⟨x,hx,he,rel⟩ := make_clear hp apart inc hz
    refine ⟨x,hx,he,?_,fun U hu => (nz U hu (zero ▸ all U hu)).elim⟩
    intro g
    apply out
    rw [show z = (fun i => diff z x i - (-1)*x i) by funext i; simp only [diff]; grind]
    exact H.closed rel g _
  obtain ⟨S,hs,small,maximum⟩ := maximal_lower (W:=W) zero
  have st := sum_le hs all
  obtain ⟨d,hd,out⟩ := point_out st small
  obtain ⟨z,hz,zne⟩ := separate hp out
  obtain ⟨b,hb,raw⟩ := supplement hp (sep T ht).2 z
  obtain ⟨x,hx,he,rel⟩ := make_clear hp apart inc raw
  have eq (y : Vec (Fin p) n) (hy : T.mem y) : dot y x = dot z y := by
    have d1 := hb _ hy
    have d2 := (sep T ht).1 hy _ rel
    rw [dot_symm,dot_diff,dot_diff] at d2
    rw [dot_symm y x]
    grind
  have vanish (y : Vec (Fin p) n) (hy : S.mem y) : dot y x = 0 :=
    (eq y (st hy)).trans (hz _ hy)
  have dn : dot d x ≠ 0 := by rwa [eq d hd]
  refine ⟨x,hx,he,fun g => dn ((sep T ht).1 hd _ g),?_⟩
  intro U hu u V hv v
  have full (Q) (hq : W Q) (q : ¬ below Q (orthVector x)) : join S Q = T :=
    maximum Q hq (fun sub => q (fun y hy => vanish y (sub hy)))
  have partialS : Partial W S := by
    clear st maximum small out hz vanish full
    induction hs with
    | start => exact .start
    | add _ h ih => exact .add ih h
  obtain ⟨y,yu,yv,ys⟩ := dist _ partialS U hu V hv d
    (by rw [full U hu u]; exact hd) (by rw [full V hv v]; exact hd)
  refine ⟨y,yu,yv,?_⟩
  have e := vanish _ ys
  rw [dot_diff] at e
  grind

theorem extend_column (hp : PrimeFlags.Prime p)
    (j : Fin n) (inc : below (kernel A (j.val+1)) P) (ne : kernel A (j.val+1) ≠ P)
    (apart : Apart E (kernel A (j.val+1))) (dist : Distributes W) (nz : Nonzero W)
    (sep : ∀ S, SumOf W S → below S (orth (kernel A (j.val+1))) ∧ Apart S P) :
    ∃ B, Keeps A B (j.val+1) ∧ below (kernel B j.val) P ∧ (orth E).mem (col B j) ∧
      ∀ U, W U → ¬ below U (orthVector (col B j)) →
      ∀ V, W V → ¬ below V (orthVector (col B j)) →
        ∃ y, U.mem y ∧ V.mem y ∧ dot y (col B j) = 1 := by
  obtain ⟨x,hx,he,out,common⟩ := choose_vector hp inc ne apart dist nz sep
  obtain ⟨B,keep,c,hc,eq⟩ := prescribe hp j x out
  refine ⟨B,keep,?_,by rw [eq]; exact scale_mem _ _ he c,?_⟩
  · intro y hy
    obtain ⟨b,hb⟩ := (kernel_step B j y).mp hy
    rw [keep.1 _ (Nat.le_refl _),eq] at hb
    let z := fun i => c * x i
    rw [show y = (fun i => (y i - b * z i) - (-b)*z i) by funext i; grind]
    exact P.closed (inc hb) (scale_mem _ _ hx _) _
  intro U hu u V hv v
  have move (y) : dot y (col B j) = c * dot y x := by rw [eq,dot_symm,dot_scale,dot_symm x y]
  have sub (S : Space p n) (a : ¬ below S (orthVector (col B j))) :
      ¬ below S (orthVector x) := by
    intro g
    apply a
    intro z hz
    change dot z (col B j) = 0
    rw [move,show dot z x = 0 from g hz]
    grind
  obtain ⟨y,yu,yv,yn⟩ := common U hu (sub U u) V hv (sub V v)
  obtain ⟨b,hb⟩ := scalar_inverse hp c hc
  obtain ⟨a,ha⟩ := scalar_inverse hp _ yn
  refine ⟨_,scale_mem _ _ yu (a*b),scale_mem _ _ yv (a*b),?_⟩
  rw [dot_scale,move,show a*b*(c*dot y x) = a*dot y x*(b*c) by grind,ha,hb]
  grind

def subsetW (W : Space p n → Prop) (S : Space p n) := fun U => W U ∧ below U S

theorem subset_sum (T : Space p n) (h : SumOf (subsetW W T) U) : SumOf W U ∧ below U T := by
  refine ⟨?_,sum_le h (fun _ g => g.2)⟩
  induction h with
  | start => exact .start
  | add _ h ih => exact .add ih h.1

theorem subset_dist (dist : Distributes W) (T : Space p n) : Distributes (subsetW W T) := by
  intro S hs U hu V hv
  apply dist S _ U hu.1 V hv.1
  induction hs with
  | start => exact .start
  | last => exact .last
  | add _ h ih => exact .add ih h.1

theorem subset_orth (B : Mat p n) (j : Fin n) (S : Space p n)
    (h : below S (orth (kernel B (j.val+1)))) (g : below S (orthVector (col B j))) :
    below S (orth (kernel B j.val)) := by
  intro y hy x hx
  obtain ⟨c,hc⟩ := (kernel_step B j x).mp hx
  have e := h hy _ hc
  rw [show (fun i => x i - c * col B j i) = axpy x (-c) (col B j) by
    funext i; unfold axpy; grind,dot_symm,dot_axpy,dot_symm (col B j),
    show dot y (col B j) = 0 from g hy,dot_symm x] at e
  grind

def RangeOrder (k h : Nat) (L : List (Slot (Fin p) n)) :=
  (L.Pairwise fun s t => t.key.val < s.key.val) ∧
  ∀ s ∈ L, k ≤ s.key.val ∧ s.key.val < h ∧
    ∀ z, s.Contains z → ∀ i : Fin n, s.key.val < i.val → z i = 0

def BoundTo (W : Space p n → Prop) (C : Mat p n) (L : List (Slot (Fin p) n)) :=
  ∀ s ∈ L, ∀ z, s.Contains z → ∃ U, W U ∧ U.mem (C.flip.inverse.act z)

/-- Choose the new columns one at a time in the annihilator of E.
All witnesses not yet assigned vanish on each completed column. A
subsequent change of coordinates can still choose the unfilled columns. -/
theorem layer (hp : PrimeFlags.Prime p) (h : Nat) (le : h ≤ n)
    (A : Mat p n) (inc : below (kernel A h) P)
    (apart : Apart E (kernel A h)) (dist : Distributes W) (nz : Nonzero W)
    (sep : ∀ S, SumOf W S → below S (orth (kernel A h)) ∧ Apart S P) :
    ∃ B, ∃ k, k ≤ h ∧ Keeps A B h ∧ kernel B k = P ∧
      (∀ i : Fin n, k ≤ i.val → i.val < h → (orth E).mem (col B i)) ∧
      ∀ C, Keeps B C k → ∃ L, RangeOrder k h L ∧ BoundTo W C L ∧
        Assigned L (transport W C.flip) := by
  induction h generalizing A W with
  | zero =>
    have eq : kernel A 0 = P := by
      apply PrimeFlags.space_ext
      intro x
      exact ⟨fun g => inc g,fun _ => by rw [kernel_full]; trivial⟩
    refine ⟨A,0,Nat.le_refl _,.refl _ _,eq,by simp,?_⟩
    intro C _
    refine ⟨[],⟨by simp,by simp⟩,by simp [BoundTo],?_⟩
    rintro _ ⟨U,hu,rfl⟩
    have e := sep _ (.add .start hu)
    rw [eq] at e
    exact (nz U hu (fun x hx => e.2 x (join_right _ _ hx) (e.1 (join_right _ _ hx)))).elim
  | succ h ih =>
    by_cases eq : kernel A (h+1) = P
    · refine ⟨A,_,Nat.le_refl _,.refl _ _,eq,fun _ _ _ => by omega,?_⟩
      intro C _
      refine ⟨[],⟨by simp,by simp⟩,by simp [BoundTo],?_⟩
      rintro _ ⟨U,hu,rfl⟩
      have e := sep _ (.add .start hu)
      rw [eq] at e
      exact (nz U hu (fun x hx => e.2 x (join_right _ _ hx) (e.1 (join_right _ _ hx)))).elim
    let j : Fin n := ⟨h,le⟩
    obtain ⟨M,kept,sub,clear,shared⟩ := extend_column hp j inc eq apart dist nz sep
    let S := orthVector (col M j)
    have dis : Apart E (kernel M h) := by
      intro x hx hg
      apply apart x hx
      rw [← kept.1 _ (Nat.le_refl _)]
      exact fun _ hy => hg _ ((kernel_index M j).1 hy)
    have sep' (T) (sum : SumOf (subsetW W S) T) :
        below T (orth (kernel M h)) ∧ Apart T P := by
      obtain ⟨small,inS⟩ := subset_sum S sum
      obtain ⟨e,f⟩ := sep _ small
      rw [← kept.1 _ (Nat.le_refl _)] at e
      exact ⟨subset_orth _ j _ e inS,f⟩
    obtain ⟨B,k,hk,preserve,bound,good,rest⟩ := ih (W:=subsetW W S) (by omega) M sub
      dis (subset_dist dist _) (fun U hu => nz U hu.1) sep'
    refine ⟨B,k,by omega,kept.comp preserve (Nat.le_succ h),bound,?_,?_⟩
    · intro i ki hi
      by_cases small : i.val < h
      · exact good i ki small
      rw [show i = j from Fin.ext (by change i.val = h; omega),preserve.2 _ (Nat.le_refl h)]
      exact clear
    intro C hc
    obtain ⟨L,⟨ord,ran⟩,incoming,reserved⟩ := rest C hc
    have lift : BoundTo W C L := by
      intro s hs z hz
      obtain ⟨U,hu,hit⟩ := incoming s hs z hz
      exact ⟨U,hu.1,hit⟩
    have weaken : ∀ s ∈ L, k ≤ s.key.val ∧ s.key.val < h+1 ∧
        ∀ z, s.Contains z → ∀ i : Fin n, s.key.val < i.val → z i = 0 :=
      fun s hs => ⟨(ran s hs).1,Nat.lt_succ_of_lt (ran s hs).2.1,(ran s hs).2.2⟩
    by_cases clearAll : ∀ U, W U → below U S
    · refine ⟨L,⟨ord,weaken⟩,lift,?_⟩
      rintro _ ⟨U,hu,rfl⟩
      exact reserved _ ⟨U,⟨hu,clearAll _ hu⟩,rfl⟩
    have eqj := (preserve.comp hc hk).2 j (Nat.le_refl h)
    have old := (kept.comp (preserve.comp hc hk) (Nat.le_succ h)).1 (h+1) (Nat.le_refl _)
    have active : ∃ U, W U ∧ ¬ below U S := by
      apply Classical.byContradiction
      intro no
      exact clearAll (fun U hu => Classical.byContradiction (fun g => no ⟨U,hu,g⟩))
    let t : Slot (Fin p) n := {
      key := j
      family := fun V => ∃ U, W U ∧ ¬ below U S ∧ V = slice C.flip j U
      nonempty := by
        obtain ⟨U,hu,out⟩ := active
        exact ⟨_,U,hu,out,rfl⟩
      normalized := by
        rintro _ ⟨U,_,_,rfl⟩ z hz
        exact hz.1
      overlap := by
        rintro _ ⟨U,hu,u,rfl⟩ _ ⟨V,hv,v,rfl⟩
        obtain ⟨z,zu,zv,one⟩ := shared U hu u V hv v
        have nz' : C.flip.act z j = 1 := (read_dual C z j).trans (by rw [eqj,one])
        exact ⟨C.flip.act z,⟨nz',by rw [C.flip.inverse_act]; exact zu⟩,
          ⟨nz',by rw [C.flip.inverse_act]; exact zv⟩⟩
    }
    refine ⟨t::L,⟨List.pairwise_cons.mpr ⟨fun s hs => (ran s hs).2.1,ord⟩,?_⟩,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | g
      · refine ⟨hk,Nat.lt_succ_self h,?_⟩
        rintro z ⟨_,⟨U,hu,_,rfl⟩,hz⟩ i hi
        have low := (sep _ (.add .start hu)).1 (join_right _ _ hz.2)
        rw [← old] at low
        have e := low _ (col_mem C i (h+1) hi)
        rw [← read_dual] at e
        change C.flip.act (C.flip.inverse.act z) i = 0 at e
        rwa [C.flip.act_inverse] at e
      exact weaken _ g
    · intro s hs z hz
      rcases List.mem_cons.mp hs with rfl | g
      · obtain ⟨_,⟨U,hu,_,rfl⟩,hit⟩ := hz
        exact ⟨U,hu,hit.2⟩
      exact lift s g z hz
    rintro _ ⟨U,hu,rfl⟩
    by_cases g : below U S
    · obtain ⟨s,hs,q,hq,sub⟩ := reserved _ ⟨U,⟨hu,g⟩,rfl⟩
      exact ⟨s,List.mem_cons_of_mem _ hs,q,hq,sub⟩
    exact ⟨t,List.mem_cons_self,_,⟨U,hu,g,rfl⟩,fun _ hx => hx.2⟩

theorem smaller_orth (inc : below H P) : below (orth P) (orth H) :=
  fun _ hx y hy => hx y (inc hy)

theorem prior_mono (inc : below H P) (ha : Apart U H) : Apart U P :=
  fun x hx hy => ha x hx (smaller_orth inc hy)

def PriorAxes (D : Space p n → Prop) (H : Space p n) (C : Mat p n) (h : Nat) :=
  ∀ U, prior D H U → ∀ i : Fin n, i.val < h → (orth U).mem (col C i)

def Shield (D : Space p n → Prop) (H : Space p n) (C : Mat p n) (L : List (Slot (Fin p) n)) :=
  ∀ U, prior D H U → ∀ y, U.mem y → Protected L (C.dual y)

def Locate (D : Space p n → Prop) (H : Space p n) (C : Mat p n) (Q : List (Slot (Fin p) n)) :=
  ∀ q ∈ Q, ∀ z, q.Contains z → ∃ U, D U ∧ U.mem (C.flip.inverse.act z) ∧
    (orth H).mem (C.flip.inverse.act z)

/-- The induction invariant. Prior dual groups annihilate every new
basis vector and every new primal correction. -/
structure Plan (W D : Space p n → Prop) (H : Space p n) (C : Mat p n) (h : Nat)
    (L Q : List (Slot (Fin p) n)) : Prop where
  ok : Compatible L Q
  prim : Assigned L (transport (fun U => W U ∧ ¬ below U H) C)
  dual : Assigned Q (transport (fun U => D U ∧ ¬ Apart U H) C.flip)
  small : ∀ s ∈ L, s.key.val < h
  ord : RangeOrder 0 h Q
  located : Locate D H C Q
  shield : Shield D H C L
  axes : PriorAxes D H C h

theorem range_tri {Q : List (Slot (Fin p) n)} (ord : RangeOrder k h Q) : Triangular Q := by
  apply List.Pairwise.imp_of_mem _ ord.1
  intro s q _ hq lt
  exact ⟨Fin.ne_of_val_ne (Nat.ne_of_lt lt),fun z hz => (ord.2 q hq).2.2 z hz s.key lt⟩

theorem append_range {Q R : List (Slot (Fin p) n)} (ord : RangeOrder k h Q)
    (tail : RangeOrder 0 k R) (le : k ≤ h) : RangeOrder 0 h (Q ++ R) := by
  refine ⟨List.pairwise_append.mpr ⟨ord.1,tail.1,?_⟩,?_⟩
  · intro s hs q hq
    exact Nat.lt_of_lt_of_le (tail.2 _ hq).2.1 (ord.2 _ hs).1
  intro s hs
  rcases List.mem_append.mp hs with a | b
  · exact ⟨Nat.zero_le _,(ord.2 _ a).2⟩
  exact ⟨Nat.zero_le _,Nat.lt_of_lt_of_le (tail.2 _ b).2.1 le,(tail.2 _ b).2.2⟩

theorem protect_last {Q : List (Slot (Fin p) n)} (j : Fin n) (ord : RangeOrder 0 (j.val+1) Q) :
    Protected Q (axis j) := by
  intro s hs z hz
  rw [axis_dot,diff,axis]
  by_cases eq : j = s.key
  · obtain ⟨U,hu,hz⟩ := hz
    rw [eq,s.normalized _ hu _ hz,ite_eq_left rfl]
    grind
  have lt := (ord.2 _ hs).2.1
  rw [(ord.2 _ hs).2.2 z hz j (by omega),ite_eq_right eq]
  grind

/-- Each pair of active primal witnesses has a shared normalized
lift whose displacement is killed by all protected dual witnesses. -/
theorem make_primal (j : Fin n) (kh : k ≤ j.val) (C : Mat p n)
    (low : kernel C (j.val+1) = H) (high : kernel C k = P)
    (clear : (orth E).mem (col C j))
    (lifts : ∀ U, Active W H P U → ∀ V, Active W H P V → ∀ x, P.mem x →
        ∃ y, U.mem y ∧ V.mem y ∧ (orth E).mem y ∧ H.mem (diff x y)) :
    ∃ s : Slot (Fin p) n, s.key = j ∧
      (∀ U, Active W H P U → ∃ V, s.family V ∧ ∀ v, V v → U.mem (C.inverse.act v)) ∧
      ∀ v, s.Contains v → H.mem (C.inverse.act (diff v (axis j))) ∧
        (orth E).mem (C.inverse.act (diff v (axis j))) := by
  let gate v := H.mem (C.inverse.act (diff v (axis j))) ∧
        (orth E).mem (C.inverse.act (diff v (axis j)))
  have norm (v) (g : gate v) : v j = 1 := by
    have e := g.1
    rw [← low] at e
    have one := e j (Nat.lt_succ_self _)
    rw [C.act_inverse,diff,axis,ite_eq_left rfl] at one
    grind
  by_cases active : ∃ U, Active W H P U
  · let group := fun V => ∃ U, Active W H P U ∧
        V = fun v => gate v ∧ U.mem (C.inverse.act v)
    have ne : ∃ V, group V := by
      obtain ⟨U,hu⟩ := active
      exact ⟨_,U,hu,rfl⟩
    have shared : ∀ V, group V → ∀ Z, group Z → ∃ v, V v ∧ Z v := by
      rintro _ ⟨U,hu,rfl⟩ _ ⟨S,hs,rfl⟩
      obtain ⟨y,yu,ys,ye,yh⟩ := lifts U hu S hs (col C j) (by rw [← high]; exact col_mem C j k kh)
      have g : gate (C.act y) := by
        unfold gate
        rw [C.inverse.sub,C.inverse_act]
        change H.mem (diff y (col C j)) ∧ (orth E).mem (diff y (col C j))
        refine ⟨?_,minus_mem ye clear⟩
        rw [show diff y (col C j) = diff (fun _ => 0) (diff (col C j) y) by
          funext i; simp only [diff]; grind]
        exact minus_mem H.zero yh
      exact ⟨_,⟨g,by rw [C.inverse_act]; exact yu⟩,⟨g,by rw [C.inverse_act]; exact ys⟩⟩
    let s : Slot (Fin p) n := ⟨j,group,ne,by rintro _ ⟨_,_,rfl⟩ v h; exact norm v h.1,shared⟩
    refine ⟨s,rfl,fun U hu => ⟨_,⟨U,hu,rfl⟩,fun _ g => g.2⟩,?_⟩
    rintro v ⟨_,⟨_,_,rfl⟩,g⟩
    exact g.1
  have g : gate (axis j) := by
    unfold gate
    rw [show diff (axis j) (axis j) = (fun _ => (0 : Fin p)) by funext i; unfold diff; grind,
      act_zero]
    exact ⟨H.zero,(orth E).zero⟩
  let s : Slot (Fin p) n := ⟨j,fun V => V = gate,⟨_,rfl⟩,
    by rintro _ rfl; exact norm,by rintro _ rfl _ rfl; exact ⟨_,g,g⟩⟩
  refine ⟨s,rfl,fun U hu => (active ⟨U,hu⟩).elim,?_⟩
  rintro v ⟨_,rfl,hv⟩
  exact hv

/-- Keep the primal pivot of a layer at its first released column.
Check cross-layer protection for both sweeps and the within-layer
condition at this pivot. -/
theorem glue_plan {L Q R : List (Slot (Fin p) n)} {s : Slot (Fin p) n}
    (j : Fin n) (kh : k ≤ j.val) (C : Mat p n)
    (low : kernel C (j.val+1) = H)
    (inc : below H P) (earlier : ∀ U, prior D H U → below U E)
    (clear : ∀ i : Fin n, k ≤ i.val → i.val ≤ j.val → (orth E).mem (col C i))
    (key : s.key = j)
    (ps : ∀ U, Active W H P U → ∃ V, s.family V ∧ ∀ v, V v → U.mem (C.inverse.act v))
    (gate : ∀ v, s.Contains v → H.mem (C.inverse.act (diff v (axis j))) ∧
        (orth E).mem (C.inverse.act (diff v (axis j))))
    (ord : RangeOrder k (j.val+1) Q) (bound : BoundTo (reduced D H P) C Q)
    (assigned : Assigned Q (transport (reduced D H P) C.flip))
    (tail : Plan W D P C k L R) :
    Plan W D H C (j.val+1) (L ++ [s]) (Q ++ R) := by
  have order := append_range ord tail.ord (Nat.le_succ_of_le kh)
  have oldDual (t) (ht : t ∈ Q) (z) (hz : t.Contains z) :
      ∃ U, prior D P U ∧ U.mem (C.flip.inverse.act z) ∧ (orth H).mem (C.flip.inverse.act z) := by
    obtain ⟨_,⟨U,hu,_,apart,rfl⟩,hit⟩ := bound t ht z hz
    exact ⟨U,⟨hu,apart⟩,hit⟩
  have located : Locate D H C (Q ++ R) := by
    intro t ht z hz
    rcases List.mem_append.mp ht with a | b
    · obtain ⟨U,hu,e⟩ := oldDual t a z hz
      exact ⟨U,hu.1,e⟩
    obtain ⟨U,hu,e,f⟩ := tail.located t b z hz
    exact ⟨U,hu,e,smaller_orth inc f⟩
  have tri : Triangular (L ++ [s]) := by
    apply List.pairwise_append.mpr
    refine ⟨tail.ok.primal,by simp,?_⟩
    intro t ht u hu
    rw [List.mem_singleton.mp hu,key]
    have lt := tail.small t ht
    refine ⟨by omega,?_⟩
    intro v hv
    have e := (gate v hv).1
    rw [← low] at e
    have z := e t.key (by change t.key.val < j.val+1; omega)
    rw [C.act_inverse,diff,axis,ite_eq_right (show t.key ≠ j by omega)] at z
    grind
  have fixDual : ∀ t ∈ Q ++ R, ∀ z, t.Contains z → Protected (L ++ [s]) z := by
    intro t ht z hz v hv a ha
    rcases List.mem_append.mp hv with u | u
    · rcases List.mem_append.mp ht with left | right
      · obtain ⟨U,hu,e,_⟩ := oldDual t left z hz
        have r := tail.shield U hu _ e v u a ha
        change dot (C.flip.act (C.flip.inverse.act z)) _ = 0 at r
        rwa [C.flip.act_inverse] at r
      exact tail.ok.keepDual t right z hz v u a ha
    have eq := List.mem_singleton.mp u
    subst v
    rw [key]
    obtain ⟨U,_,_,orthog⟩ := located t ht z hz
    have e := orthog _ (gate a ha).1
    rw [dot_symm,← C.isPair,C.act_inverse] at e
    change dot _ (C.flip.act (C.flip.inverse.act z)) = 0 at e
    rw [C.flip.act_inverse,dot_symm] at e
    exact e
  have fixPrimal : ∀ t ∈ L ++ [s], Protected (Q ++ R) (axis t.key) := by
    intro t ht
    rcases List.mem_append.mp ht with g | g
    · intro q hq z hz
      rcases List.mem_append.mp hq with a | b
      · obtain ⟨U,hu,uz,_⟩ := oldDual q a z hz
        have lt := tail.small t g
        have ne := (ord.2 q a).1
        have e := tail.axes U hu t.key lt _ uz
        rw [dot_symm,← read_dual] at e
        change C.flip.act (C.flip.inverse.act z) t.key = 0 at e
        rw [C.flip.act_inverse] at e
        rw [axis_dot,diff,e,axis,ite_eq_right (show t.key ≠ q.key by omega)]
        grind
      exact tail.ok.keepPrimal t g q b z hz
    rw [List.mem_singleton.mp g,key]
    exact protect_last j order
  refine ⟨⟨tri,range_tri order,fixDual,fixPrimal⟩,?_,?_,?_,order,located,?_,?_⟩
  · rintro _ ⟨U,⟨hu,out⟩,rfl⟩
    by_cases sub : below U P
    · obtain ⟨V,hv,sub'⟩ := ps U ⟨hu,sub,out⟩
      exact ⟨s,List.mem_append_right _ (by simp),V,hv,sub'⟩
    obtain ⟨t,ht,V,hv,sub'⟩ := tail.prim _ ⟨U,⟨hu,sub⟩,rfl⟩
    exact ⟨t,List.mem_append_left _ ht,V,hv,sub'⟩
  · rintro _ ⟨U,⟨hu,out⟩,rfl⟩
    by_cases done : Apart U P
    · obtain ⟨t,ht,V,hv,sub⟩ := assigned _ ⟨_,⟨U,hu,out,done,rfl⟩,rfl⟩
      exact ⟨t,List.mem_append_left _ ht,V,hv,fun x hx => (sub x hx).1⟩
    obtain ⟨t,ht,V,hv,sub⟩ := tail.dual _ ⟨U,⟨hu,done⟩,rfl⟩
    exact ⟨t,List.mem_append_right _ ht,V,hv,sub⟩
  · intro t ht
    rcases List.mem_append.mp ht with a | a
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (tail.small _ a)) kh)
    rw [List.mem_singleton.mp a,key]
    exact Nat.lt_succ_self _
  · intro U hu y hy t ht z hz
    rcases List.mem_append.mp ht with a | a
    · exact tail.shield U ⟨hu.1,prior_mono inc hu.2⟩ y hy t a z hz
    have e := List.mem_singleton.mp a
    subst t
    rw [key,dot_symm]
    have g := (gate z hz).2 _ (earlier U hu hy)
    rw [← C.isPair,C.act_inverse] at g
    exact g
  intro U hu i hi
  by_cases lt : i.val < k
  · exact tail.axes U ⟨hu.1,prior_mono inc hu.2⟩ i lt
  exact smaller_orth (earlier U hu) (clear i (by omega) (by omega))

/-- Extend a partial order from H to the ambient space. The outer
induction grows primal partial sums. The inner induction in layer
orders the shrunk dual witnesses. -/
theorem assembly (hp : PrimeFlags.Prime p) (data : Incidence W D)
    (h : Nat) (le : h ≤ n) (A : Mat p n) (low : Partial W (kernel A h)) :
    ∃ C, Keeps A C h ∧ ∃ L Q, Plan W D (kernel A h) C h L Q := by
  induction h using Nat.strongRecOn generalizing A with
  | ind h ih =>
    let H := kernel A h
    by_cases full : H = PrimeFlags.full p (Fin n)
    · have h0 := full_zero hp h le full
      refine ⟨A,.refl _ _,[],[],⟨by simp [Triangular],by simp [Triangular],by simp,by simp⟩,
        ?_,?_,by simp,by simp [RangeOrder],by simp [Locate],by simp [Shield,Protected],?_⟩
      · rintro _ ⟨U,⟨hu,out⟩,_⟩
        exact (out (by rw [show kernel A h = _ from full]; exact fun _ _ => trivial)).elim
      · rintro _ ⟨U,⟨hu,out⟩,_⟩
        apply False.elim
        apply out
        intro y _ hy
        rw [show kernel A h = _ from full] at hy
        funext i
        rw [← dot_axis y i]
        exact hy _ trivial
      intro _ _ i hi
      omega
    obtain ⟨P,pw,inc,ne,adj⟩ := next_layer low full
    obtain ⟨E,_,earlier,apart,_,lifts⟩ := protected_lifts hp data low adj
    obtain ⟨dist,nz⟩ := reduced_distributes data low pw
    have sep (S) (hs : SumOf (reduced D H P) S) :
        below S (orth H) ∧ Apart S P := by
      obtain ⟨T,_,safe,rfl⟩ := reduced_sums data low pw hs
      exact ⟨fun _ g => g.2,fun x hx => safe x hx.1⟩
    obtain ⟨B,k,hk,keep,eq,clear,localOrder⟩ := layer hp h le A inc apart dist nz sep
    have lt : k < h := by
      have neq : k ≠ h := by
        intro e
        subst k
        exact ne (eq.symm.trans (keep.1 _ (Nat.le_refl _)))
      omega
    obtain ⟨C,preserve,L,R,tail⟩ := ih k lt (by omega) B (by rw [eq]; exact pw)
    rw [eq] at tail
    obtain ⟨Q,order,bound,assigned⟩ := localOrder C preserve
    have combined := keep.comp preserve hk
    have held := combined.1 _ (Nat.le_refl h)
    have now := (preserve.1 k (Nat.le_refl _)).trans eq
    have clean (i : Fin n) (ki : k ≤ i.val) (hi : i.val < h) : (orth E).mem (col C i) := by
      rw [preserve.2 _ ki]
      exact clear i ki hi
    cases h with
    | zero => omega
    | succ h =>
      let j : Fin n := ⟨h,le⟩
      have kj : k ≤ j.val := Nat.le_of_lt_succ lt
      obtain ⟨s,key,primal,gate⟩ := make_primal j kj C held now
        (clean j kj (Nat.lt_succ_self h)) lifts
      exact ⟨C,combined,L ++ [s],Q ++ R,glue_plan j kj C held inc earlier
        (fun i ki hi => clean i ki (Nat.lt_succ_of_le hi)) key primal gate order bound assigned tail⟩

/-- One basis and two compatible orders from incidence alone. -/
theorem two_sided_order (hp : PrimeFlags.Prime p) (data : Incidence W D)
    (nz : Nonzero W) (nz' : Nonzero D) :
    ∃ C : Mat p n, ∃ L Q, Compatible L Q ∧ Assigned L (transport W C) ∧
      Assigned Q (transport D C.flip) := by
  let A := GL.identity (Fin p) n
  have eq := kernel_empty A n (Nat.le_refl _)
  obtain ⟨C,_,L,Q,plan⟩ := assembly hp data n (Nat.le_refl _) A (by rw [eq]; exact .start)
  rw [eq] at plan
  refine ⟨C,L,Q,plan.ok,?_,?_⟩
  · rintro _ ⟨U,hu,rfl⟩
    exact plan.prim _ ⟨U,⟨hu,nz U hu⟩,rfl⟩
  rintro _ ⟨U,hu,rfl⟩
  have out : ¬ Apart U (PrimeFlags.trivialSpace p (Fin n)) := by
    intro g
    apply nz' U hu
    intro y hy
    apply g y hy
    intro z hz
    rw [show z = (fun _ => 0) from hz,dot_symm]
    exact (orth (PrimeFlags.full p (Fin n))).zero y trivial
  exact plan.dual _ ⟨U,⟨hu,out⟩,rfl⟩

/-- A bijection on matrix representatives of the original flags with
both containment implications at all local times. -/
theorem two_sided_change (hp : PrimeFlags.Prime p) (data : Incidence W D)
    (nz : Nonzero W) (nz' : Nonzero D) : ∃ c, Joint W D c := by
  obtain ⟨C,L,Q,ok,pr,du⟩ := two_sided_order hp data nz nz'
  refine ⟨C.inverse.translate.seq (couple L Q),?_⟩
  intro X h hn
  obtain ⟨pcover,dcover⟩ := simultaneous ok (X.mul C.inverse) h hn
  constructor
  · rintro ⟨_,⟨U,hu,rfl⟩,hit⟩
    obtain ⟨s,hs,S,hS,inc⟩ := pr _ ⟨U,hu,rfl⟩
    exact coordinate_hit _ s.key (pcover s hs S hS (fun x hx => hit _ (inc x hx)))
  rintro ⟨_,⟨U,hu,rfl⟩,hit⟩
  obtain ⟨q,hq,T,hT,inc⟩ := du _ ⟨U,hu,rfl⟩
  apply coordinate_hit _ q.key
  apply dcover q hq T hT
  intro y hy
  apply (suffix_iff _ _ hn _).mp
  have e := (suffix_iff X h hn _).mpr (hit _ (inc y hy))
  exact e

/-- Two-sided comparison at fixed word from the four-space
sum-intersection identities. There are no input basis choices. -/
theorem incidence_chains (hp : PrimeFlags.Prime p) {d : Nat} {r : Fin d → Nat}
    (test : Fin d → Fin d → Nat → Nat → Prop)
    (W D : ∀ i, Space p (r i) → Prop)
    (data : ∀ i, Incidence (W i) (D i))
    (nz : ∀ i, Nonzero (W i)) (nz' : ∀ i, Nonzero (D i))
    (u : Uniform (Tuple p r)) :
    count u.outcomes (fun L => cubicPass test (history hp L)) ≤
    count u.outcomes (fun L =>
      passes test (fun i => raw (W i)) (fun i => raw (D i)) (history hp L)) :=
  count_joint hp test W D (fun i => two_sided_change hp (data i) (nz i) (nz' i)) u

/-- Two-sided comparison on the original ambient subgroup paths. -/
theorem incidence_comparison (hp : PrimeFlags.Prime p) {d : Nat} {r : Fin d → Nat}
    (test : List Nat → Fin d → Fin d → Nat → Nat → Prop)
    (W D : ∀ i, Space p (r i) → Prop)
    (data : ∀ i, Incidence (W i) (D i))
    (nz : ∀ i, Nonzero (W i)) (nz' : ∀ i, Nonzero (D i)) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => cubicPass (test w.reverse) (history hp L)))
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => passes (test w.reverse) (fun i => raw (W i)) (fun i => raw (D i))
          (history hp L))) := by
  classical
  apply PrimeFlags.recombine
  intro w _
  have one (i : Fin d) : Exhaustible (Chain p (r i)) :=
    (GL.finite (n:=r i) (Exhaustible.fin p)).image chainOf (all_chains hp)
  obtain ⟨u⟩ := ((Exhaustible.fin d).pi one (fun _ => chainOf (GL.identity _ _))).uniform
  exact ⟨_,_,PrimeFlags.count_predicate u.outcomes u.nd u.all _,
    PrimeFlags.count_predicate u.outcomes u.nd u.all _,
    incidence_chains hp (test w.reverse) W D data nz nz' u⟩

end LatticeFiltration.FlagRepresentatives.Ordering

namespace LatticeFiltration.FlagRepresentatives.Ordering
open Lean.Grind AdaptiveFlags

variable {p n : Nat} [NeZero p] {H P U V E : Space p n} {W D : Space p n → Prop}
    {A : Mat p n}

def Aligned (A : Mat p n) (H : Space p n) : Prop :=
  ∃ mask : Fin n → Prop, ∀ x, H.mem x ↔ ∀ i, mask i → A.act x i = 0

def Member (W D : Space p n → Prop) (H : Space p n) : Prop :=
  Partial W H ∨ ∃ E, SumOf D E ∧ H = orth E

/-- A separate basis may be chosen for each quadruple. The matrix
gives the coordinates of the vectors in that basis. -/
def Four (W D : Space p n → Prop) : Prop :=
  ∀ H, Member W D H → ∀ U, Member W D U → ∀ V, Member W D V → ∀ E, Member W D E →
    ∃ A, Aligned A H ∧ Aligned A U ∧ Aligned A V ∧ Aligned A E

theorem Aligned.orthogonal (h : Aligned A H) : Aligned A.flip (orth H) := by
  obtain ⟨mask,eq⟩ := h
  refine ⟨fun i => ¬ mask i,?_⟩
  intro y
  constructor
  · intro hy i openSlot
    rw [show A.flip.act y i = _ from read_dual A y i]
    apply hy
    apply (eq _).mpr
    intro l hl
    rw [col,A.act_inverse]
    exact ite_eq_right (fun g : l = i => openSlot (g ▸ hl))
  intro killed x hx
  rw [dot_symm,← A.isPair]
  have zero (i) : A.act x i * A.dual y i = 0 := by
    by_cases h : mask i
    · rw [(eq x).mp hx i h]; grind
    rw [show A.dual y i = 0 from killed i h]
    grind
  unfold dot
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    change A.act x i * A.dual y i + _ = 0
    rw [zero,ih]
    grind

theorem Aligned.unorthogonal (hp : PrimeFlags.Prime p) (h : Aligned A (orth H)) :
    Aligned A.flip H := by
  have e := h.orthogonal
  rwa [double_orth hp] at e

/-- Keep just the coordinates forced to vanish on H. This same
representative of x modulo H lies in each aligned summand U for
which x is in H + U. -/
theorem Aligned.representative (h : Aligned A H) (x : Vec (Fin p) n) :
    ∃ y, H.mem (diff x y) ∧ ∀ U, Aligned A U → (join H U).mem x → U.mem y := by
  classical
  obtain ⟨mask,eq⟩ := h
  obtain ⟨y,e⟩ := A.onto (fun i => if mask i then A.act x i else 0)
  refine ⟨y,(eq _).mpr ?_,?_⟩
  · intro i hi
    rw [A.sub,diff,e]
    simp only [ite_eq_left hi]; grind
  rintro U ⟨m,coords⟩ ⟨z,hz,hd⟩
  apply (coords _).mpr
  intro i hi
  rw [e]
  by_cases hm : mask i
  · simp only [ite_eq_left hm]
    have a := (eq _).mp hd i hm
    rw [A.sub,diff,(coords _).mp hz i hi] at a
    grind
  exact ite_eq_right hm

theorem generating (u : W U) : Partial W U := by
  have eq : join (PrimeFlags.trivialSpace p (Fin n)) U = U := by
    apply PrimeFlags.space_ext
    intro x
    constructor
    · apply join_le _ (fun _ hx => hx)
      intro y hy
      rw [show y = (fun _ => 0) from hy]
      exact U.zero
    exact fun hx => join_right _ _ hx
  exact eq ▸ (Partial.add .start u)

theorem Four.incidence (hp : PrimeFlags.Prime p) (four : Four W D) : Incidence W D := by
  have dualMember (U) (hu : D U) : Member W D (orth U) := by
    have hu' : SumOf D U := by
      have eq : join (PrimeFlags.trivialSpace p (Fin n)) U = U := by
        apply PrimeFlags.space_ext
        intro x
        constructor
        · apply join_le _ (fun _ hx => hx)
          intro y hy
          rw [show y = (fun _ => 0) from hy]
          exact U.zero
        exact fun hx => join_right _ _ hx
      exact eq ▸ (SumOf.add .start hu)
    exact .inr ⟨U,hu',rfl⟩
  constructor
  · intro H hh U hu V hv x hx closed
    obtain ⟨A,h,u,v,_⟩ := four H (.inl hh) _ (.inr ⟨U,hu,rfl⟩) _ (dualMember _ hv) H (.inl hh)
    obtain ⟨y,ey,ok⟩ := (u.unorthogonal hp).representative x
    have e := ok _ h.orthogonal (join_right _ _ closed)
    exact ⟨y,⟨ok _ (v.unorthogonal hp) hx,e⟩,ey,minus_mem closed e⟩
  · intro H hh U hu V hv E he x xu xv xe
    obtain ⟨A,h,u,v,e⟩ := four H (.inl hh) U (.inl (generating hu)) V (.inl (generating hv))
      _ (.inr ⟨E,he,rfl⟩)
    obtain ⟨y,ey,ok⟩ := h.representative x
    exact ⟨y,ok U u xu,ok V v xv,ok _ e xe,ey⟩
  intro H hh S hs U hu V hv x xu xv closed
  obtain ⟨A,h,s,u,v⟩ := four H (.inl hh) _ (.inr ⟨S,hs,rfl⟩)
    _ (dualMember _ hu) _ (dualMember _ hv)
  obtain ⟨y,ey,ok⟩ := (s.unorthogonal hp).representative x
  exact ⟨y,ok U (u.unorthogonal hp) xu,ok V (v.unorthogonal hp) xv,
    ok _ h.orthogonal (join_right _ _ closed),ey⟩

/-- The finite-field comparison of CCXXX §6, including the ordering
argument, the joint transformation and the original chain counts.
The geometric task is to verify Four and the witness interpretation. -/
theorem four_comparison (hp : PrimeFlags.Prime p) {d : Nat} {r : Fin d → Nat}
    (test : List Nat → Fin d → Fin d → Nat → Nat → Prop)
    (W D : ∀ i, Space p (r i) → Prop)
    (four : ∀ i, Four (W i) (D i))
    (nz : ∀ i, Nonzero (W i)) (nz' : ∀ i, Nonzero (D i)) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => cubicPass (test w.reverse) (history hp L)))
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => passes (test w.reverse) (fun i => raw (W i)) (fun i => raw (D i))
          (history hp L))) :=
  incidence_comparison hp test W D (fun i => (four i).incidence hp) nz nz'

end LatticeFiltration.FlagRepresentatives.Ordering

namespace LatticeFiltration.FlagRepresentatives.Ordering
open AdaptiveFlags

/-- A selected adjacent cut and the two counts it sees at a common
prefix of the deletion word. -/
def prefixTest {d : Nat} (selected : Fin d → Prop) (w : List Nat)
    (i j : Fin d) (a b : Nat) : Prop :=
  selected i ∧ j.val = i.val+1 ∧ ∃ t ≤ w.length,
    (w.take t).count i.val = a ∧ (w.take t).count j.val = b

/-- All selected adjacent cuts at every prefix of the actual prime
chain. Both counts are in the same ambient sample space. -/
theorem prefix_comparison {p d : Nat} [NeZero p] (hp : PrimeFlags.Prime p)
    {r : Fin d → Nat} (selected : Fin d → Prop) (W D : ∀ i, Space p (r i) → Prop)
    (four : ∀ i, Four (W i) (D i))
    (nz : ∀ i, Nonzero (W i)) (nz' : ∀ i, Nonzero (D i)) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => cubicPass (prefixTest selected w.reverse) (history hp L)))
      (PrimeFlags.AmbientEvent hp (r:=r)
        (fun w L => passes (prefixTest selected w.reverse)
          (fun i => raw (W i)) (fun i => raw (D i)) (history hp L))) :=
  four_comparison hp (prefixTest selected) W D four nz nz'

end LatticeFiltration.FlagRepresentatives.Ordering
