import Std

/-!
CCXXVIII, Theorem 3. Work within one orbit under diagonal sign changes.
The first part starts with the precision and its principal inverses
and uses the exact signed trace formula for the refitted loss. The
last part constructs the orbit from singleton and pair determinants
and edge products on chordless cycles. Extracting those products by
determinant expansion is a separate step.
All deletion sets are finite lists without repetitions.
-/
namespace LatticeFiltration.NeuralSigns

open Lean.Grind Std

section Trace

variable {ι F : Type} [Field F]

/-- Paths, allowing a path of length zero. -/
inductive Reach (e : ι → ι → Prop) : ι → ι → Prop where
  | here (i) : Reach e i i
  | step {i j k} : e i j → Reach e j k → Reach e i k

private def total : List ι → (ι → F) → F
  | [], _ => 0
  | i :: l, f => f i + total l f

private theorem total_eq {l : List ι} {f g : ι → F}
    (h : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, total, h i List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem total_zero {l : List ι} {f : ι → F}
    (h : ∀ i ∈ l, f i = 0) : total l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, h i List.mem_cons_self, AddCommMonoid.zero_add,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

variable [DecidableEq ι]

/-- A column of the inverse solves the corresponding unit-vector system. -/
def Solves (P : ι → ι → F) (l : List ι) (j : ι) (v : ι → F) : Prop :=
  ∀ i ∈ l, total l (fun k => P i k * v k) = if i = j then 1 else 0

/-- Symmetric precision and symmetric principal inverses. The column
condition states existence and uniqueness on the indicated coordinates.
No condition is imposed outside the principal block. -/
structure Inverses (ι F : Type) [DecidableEq ι] [Field F] where
  P : ι → ι → F
  B : List ι → ι → ι → F
  symm : ∀ i j, P i j = P j i
  symmB : ∀ l, l.Nodup → ∀ i ∈ l, ∀ j ∈ l, B l i j = B l j i
  column : ∀ l, l.Nodup → ∀ j ∈ l, ∀ v, Solves P l j v ↔ ∀ i ∈ l, v i = B l i j

namespace Inverses

variable (M : Inverses ι F)

def edge (i j : ι) : Prop := M.P i j ≠ 0

private theorem solves {l : List ι} (nd : l.Nodup) {j : ι} (hj : j ∈ l) :
    Solves M.P l j (fun i => M.B l i j) :=
  (M.column l nd j hj _).mpr (fun _ _ => rfl)

/-- Restricting a solution to the component of its source still solves
the equations. Uniqueness forces every discarded entry to vanish. -/
theorem connected {l : List ι} (nd : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l)
    (nz : M.B l i j ≠ 0) : Reach M.edge i j := by
  classical
  let v := fun k => if Reach M.edge k j then M.B l k j else 0
  have sol : Solves M.P l j v := by
    intro k hk
    by_cases h : Reach M.edge k j
    · rw [← M.solves nd hj k hk]
      apply total_eq
      intro x _
      by_cases a : M.P k x = 0
      · rw [a, Semiring.zero_mul, Semiring.zero_mul]
      have r : Reach M.edge x j :=
        .step (j := k) (show M.P x k ≠ 0 by rw [M.symm]; exact a) h
      simp [v, r]
    · have ne : k ≠ j := by rintro rfl; exact h (.here _)
      rw [ite_eq_right ne]
      apply total_zero
      intro x _
      by_cases a : M.P k x = 0
      · rw [a, Semiring.zero_mul]
      have r : ¬ Reach M.edge x j := fun b => h (.step a b)
      simp [v, r, Semiring.mul_zero]
  have eq := (M.column l nd j hj v).mp sol i hi
  apply Classical.byContradiction
  intro hn
  exact nz (eq.symm.trans (ite_eq_right hn))

/-- The list stores all vertices after the first. -/
private inductive Chordless (P : ι → ι → F) : ι → List ι → ι → Prop where
  | one (i) : Chordless P i [] i
  | cons {i k l j} (tail : Chordless P k l j) (fresh : i ∉ k :: l)
      (next : P i k ≠ 0) (skip : ∀ x ∈ l, P i x = 0) :
      Chordless P i (k :: l) j

omit [DecidableEq ι] in
private theorem Chordless.valid {P : ι → ι → F} {i j : ι} {l : List ι}
    (p : Chordless P i l j) : (i :: l).Nodup ∧ j ∈ i :: l := by
  induction p with
  | one => simp
  | cons _ fresh _ _ ih =>
    exact ⟨List.nodup_cons.mpr ⟨fresh, ih.1⟩, List.mem_cons_of_mem _ ih.2⟩

omit [DecidableEq ι] in
/-- Extend a chordless tail by jumping to the last available neighbor. -/
private theorem Chordless.extend {P : ι → ι → F} {i k j : ι} {l : List ι}
    (p : Chordless P k l j)
    (hit : ∃ x ∈ k :: l, i = x ∨ P i x ≠ 0) : ∃ t, Chordless P i t j := by
  induction p with
  | one k =>
    simp only [List.mem_singleton, exists_eq_left] at hit
    rcases hit with rfl | edge
    · exact ⟨[], .one _⟩
    by_cases h : i = k
    · subst k; exact ⟨[], .one _⟩
    exact ⟨[k], .cons (.one _) (by simp [h]) edge (by simp)⟩
  | @cons k y l j tail fresh next skip ih =>
    by_cases ht : ∃ x ∈ y :: l, i = x ∨ P i x ≠ 0
    · exact ih ht
    by_cases h : i = k
    · subst i; exact ⟨_, .cons tail fresh next skip⟩
    obtain ⟨x, hx, rel⟩ := hit
    rcases List.mem_cons.mp hx with rfl | mem
    · refine ⟨_, .cons (.cons tail fresh next skip) ?_ (rel.resolve_left h) ?_⟩
      · exact fun hz => ht ⟨i, (List.mem_cons.mp hz).resolve_left h, .inl rfl⟩
      · intro z hz
        exact Classical.byContradiction fun hn => ht ⟨z, hz, .inr hn⟩
    · exact False.elim (ht ⟨x, mem, rel⟩)

private theorem short {i j : ι} (p : Reach M.edge i j) :
    ∃ t, Chordless M.P i t j := by
  induction p with
  | here i => exact ⟨[], .one _⟩
  | @step i k j edge _ ih =>
    obtain ⟨_, t⟩ := ih
    exact t.extend ⟨k, List.mem_cons_self, .inr edge⟩

/-- A zero at the first endpoint propagates down the path, contradicting
the final unit right-hand side. This avoids a cofactor formula. -/
private theorem Chordless.nonzero {P : ι → ι → F} {i j : ι} {l : List ι}
    (p : Chordless P i l j) {v : ι → F} (h : Solves P (i :: l) j v) : v i ≠ 0 := by
  intro hi
  induction p with
  | one i =>
    have eq := h i List.mem_cons_self
    simp [total, hi, Semiring.mul_zero, AddCommMonoid.add_zero] at eq
    grind
  | @cons i k l j tail fresh next skip ih =>
    have ne : i ≠ j := fun eq => fresh (eq ▸ tail.valid.2)
    have eq := h i List.mem_cons_self
    have z : total l (fun x => P i x * v x) = 0 :=
      total_zero (fun x hx => by rw [skip x hx, Semiring.zero_mul])
    rw [total, total, z, hi, Semiring.mul_zero, AddCommMonoid.zero_add,
      AddCommMonoid.add_zero, ite_eq_right ne] at eq
    apply ih _ ((Field.of_mul_eq_zero eq).resolve_left next)
    intro x hx
    have eq' := h x (List.mem_cons_of_mem _ hx)
    rw [total, hi, Semiring.mul_zero, AddCommMonoid.zero_add] at eq'
    exact eq'

/-- The union of the supports of all principal inverses is exactly
the reachability relation of the precision graph. -/
theorem support_iff (i j : ι) :
    (∃ l, l.Nodup ∧ i ∈ l ∧ j ∈ l ∧ M.B l i j ≠ 0) ↔ Reach M.edge i j := by
  constructor
  · rintro ⟨_, nd, hi, hj, nz⟩
    exact M.connected nd hi hj nz
  · intro h
    obtain ⟨l, p⟩ := M.short h
    exact ⟨i :: l, p.valid.1, List.mem_cons_self, p.valid.2,
      p.nonzero (M.solves p.valid.1 p.valid.2)⟩

end Inverses

/-- Reading an edge reveals whether the two sign bits agree. A graph
with both orientations models unordered observations. -/
def Agree (e : ι → ι → Prop) (s t : ι → Bool) : Prop :=
  ∀ i j, e i j → (s i = s j ↔ t i = t j)

omit [DecidableEq ι] in
theorem Agree.path {e : ι → ι → Prop} {s t : ι → Bool} (h : Agree e s t) :
    Agree (Reach e) s t := by
  intro i j p
  induction p with
  | here => simp
  | @step i k j edge _ ih =>
    have trans : ∀ a b c x y z : Bool, (a = b ↔ x = y) → (b = c ↔ y = z) →
        (a = c ↔ x = z) := by decide
    exact trans _ _ _ _ _ _ (h i k edge) ih

private def flip (i : ι) (s : ι → Bool) : ι → Bool :=
  fun k => if i = k then !s k else s k

private theorem Agree.flip {e : ι → ι → Prop} {s t : ι → Bool} (h : Agree e s t) (i : ι) :
    Agree e (flip i s) (flip i t) := by
  intro k l he
  have aux : ∀ a b x y u v : Bool, (a = b ↔ x = y) →
      ((if u then !a else a) = (if v then !b else b) ↔
       (if u then !x else x) = (if v then !y else y)) := by decide
  simpa [LatticeFiltration.NeuralSigns.flip] using
    aux _ _ _ _ (decide (i = k)) (decide (i = l)) (h k l he)

/-- A signed quadratic form, including the unchanged diagonal. -/
def form (l : List ι) (W : ι → ι → F) (s : ι → Bool) : F :=
  total l fun i => total l fun j => if s i = s j then W i j else -W i j

private def mixed (i j : ι) (f : (ι → Bool) → F) (s : ι → Bool) : F :=
  f s - f (flip i s) - f (flip j s) + f (flip j (flip i s))

private theorem mixed_total (i j : ι) (l : List ι)
    (f : (ι → Bool) → ι → F) (s : ι → Bool) :
    mixed i j (fun t => total l (f t)) s =
    total l (fun x => mixed i j (fun t => f t x) s) := by
  induction l with
  | nil => simp only [mixed, total]; grind
  | cons k l ih =>
    unfold mixed at ih ⊢
    simp only [total]
    grind

private theorem mixed_entry (i j k x : ι) (ne : i ≠ j) (a : F) (s : ι → Bool) :
    mixed i j (fun t => if t k = t x then a else -a) s =
      (if k = i then if x = j then 4 * (if s k = s x then a else -a) else 0 else 0) +
      (if k = j then if x = i then 4 * (if s k = s x then a else -a) else 0 else 0) := by
  unfold mixed flip
  by_cases hk : k = i <;> by_cases hj : k = j <;>
    by_cases hx : x = i <;> by_cases hy : x = j <;>
    first | grind | (cases h₁ : s k <;> cases h₂ : s x <;> grind)

omit [DecidableEq ι] in
private theorem total_add (l : List ι) (f g : ι → F) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp only [total]; grind
  | cons k l ih => rw [total, total, total, ih]; grind

private theorem total_at (l : List ι) (nd : l.Nodup) {i : ι} (hi : i ∈ l)
    (f : ι → F) : total l (fun x => if x = i then f x else 0) = f i := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [total]
    rcases List.mem_cons.mp hi with rfl | mem
    · rw [ite_eq_left rfl, total_zero (l := l) (f := fun x => if x = i then f x else 0) ?_,
          AddCommMonoid.add_zero]
      exact fun x hx => ite_eq_right (show x ≠ i from fun h => fresh (h ▸ hx))
    · have h : k ≠ i := fun e => fresh (e ▸ mem)
      rw [ite_eq_right h, AddCommMonoid.zero_add, ih tail mem]

private theorem total_pair (l : List ι) (nd : l.Nodup) {i j : ι}
    (hi : i ∈ l) (hj : j ∈ l) (f : ι → ι → F) :
    total l (fun x => total l (fun y => if x = i then if y = j then f x y else 0 else 0))
      = f i j := by
  rw [← total_at l nd hi (fun x => f x j)]
  apply total_eq
  intro x _
  by_cases h : x = i
  · simp only [h, ↓reduceIte]
    exact total_at l nd hj (f i)
  · simp only [h, ↓reduceIte]
    exact total_zero (fun _ _ => rfl)

/-- Four trace evaluations isolate a single unordered off-diagonal entry. -/
private theorem isolate (l : List ι) (nd : l.Nodup) {i j : ι} (hi : i ∈ l)
    (hj : j ∈ l) (ne : i ≠ j) (W : ι → ι → F) (sym : W i j = W j i)
    (s : ι → Bool) :
    mixed i j (form l W) s = 8 * (if s i = s j then W i j else -W i j) := by
  unfold form
  rw [mixed_total]
  simp only [mixed_total, mixed_entry i j _ _ ne, total_add]
  rw [total_pair l nd hi hj, total_pair l nd hj hi, ← sym]
  grind

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- An exact criterion for *one* deletion set under any undirected
collection of extra relative-sign readings. Paths may leave the set. -/
theorem form_iff (e : ι → ι → Prop) (undirected : ∀ i j, e i j → e j i)
    (l : List ι) (nd : l.Nodup) (W : ι → ι → F)
    (sym : ∀ i ∈ l, ∀ j ∈ l, W i j = W j i) :
    (∀ s t, Agree e s t → form l W s = form l W t) ↔
      ∀ i ∈ l, ∀ j ∈ l, W i j ≠ 0 → Reach e i j := by
  classical
  constructor
  · intro h i hi j hj nz
    by_cases ne : i = j
    · subst j; exact .here _
    apply Classical.byContradiction
    intro miss
    let s : ι → Bool := fun _ => false
    let t : ι → Bool := fun k => decide (Reach e k j)
    have ht : Agree e s t := by
      intro k x edge
      have eq : Reach e k j ↔ Reach e x j :=
        ⟨fun p => .step (undirected k x edge) p, fun p => .step edge p⟩
      simp [s, t, eq]
    have eq : mixed i j (form l W) s = mixed i j (form l W) t := by
      unfold mixed
      rw [h _ _ ht, h _ _ (ht.flip i), h _ _ (ht.flip j), h _ _ ((ht.flip i).flip j)]
    rw [isolate l nd hi hj ne W (sym i hi j hj),
      isolate l nd hi hj ne W (sym i hi j hj)] at eq
    simp [s, t, miss, Reach.here] at eq
    grind
  · intro h s t agree
    apply total_eq
    intro i hi
    apply total_eq
    intro j hj
    by_cases z : W i j = 0
    · simp [z, show -(0 : F) = 0 by grind]
    · simp only [agree.path i j (h i hi j hj z)]

namespace Inverses

variable (M : Inverses ι F) (U : ι → ι → F)

/-- Here U denotes the output *Gram*, rather than the output matrix. -/
def loss (l : List ι) (s : ι → Bool) : F :=
  form l (fun i j => M.B l i j * U i j) s

/-- All losses are recoverable from relative signs on e exactly when
every nonorthogonal output pair in a precision component is joined in e. -/
theorem recover_iff (sym : ∀ i j, U i j = U j i)
    (e : ι → ι → Prop) (undirected : ∀ i j, e i j → e j i) :
    (∀ l, l.Nodup → ∀ s t, Agree e s t → M.loss U l s = M.loss U l t) ↔
      ∀ i j, Reach M.edge i j → U i j ≠ 0 → Reach e i j := by
  have one (l : List ι) (nd : l.Nodup) :=
    form_iff e undirected l nd (fun i j => M.B l i j * U i j)
      (fun i hi j hj => by rw [M.symmB l nd i hi j hj, sym i j])
  constructor
  · intro h i j r nz
    obtain ⟨l, nd, hi, hj, hab⟩ := (M.support_iff i j).mpr r
    exact (one l nd).mp (h l nd) i hi j hj
      (fun z => nz ((Field.of_mul_eq_zero z).resolve_left hab))
  · intro h l nd
    apply (one l nd).mpr
    intro i hi j hj nz
    exact h i j (M.connected nd hi hj (fun z => nz (by rw [z, Semiring.zero_mul])))
      (fun z => nz (by rw [z, Semiring.mul_zero]))

/-- Theorem 3 inside the sign orbit. No extra sign readings are available. -/
theorem identifiable_iff (sym : ∀ i j, U i j = U j i) :
    (∀ l, l.Nodup → ∀ s t, M.loss U l s = M.loss U l t) ↔
      ∀ i j, i ≠ j → Reach M.edge i j → U i j = 0 := by
  have test := M.recover_iff U sym (fun _ _ => False) (fun _ _ h => h)
  constructor
  · intro h i j ne path
    apply Classical.byContradiction
    intro nz
    have p := test.mp (fun l nd s t _ => h l nd s t) i j path nz
    cases p with
    | here => exact ne rfl
    | step e _ => exact e
  · intro h l nd s t
    apply test.mpr _ l nd s t (fun _ _ e => e.elim)
    intro i j path nz
    by_cases eq : i = j
    · subst j; exact .here _
    exact False.elim (nz (h i j eq path))

/-- Under nonorthogonality on precision edges, agreement of losses on
two-element sets already implies agreement of signs along every path. -/
theorem pairs_determine (sym : ∀ i j, U i j = U j i)
    (visible : ∀ i j, i ≠ j → M.edge i j → U i j ≠ 0)
    {s t : ι → Bool} (pairs : ∀ i j, i ≠ j → M.loss U [i,j] s = M.loss U [i,j] t) :
    Agree (Reach M.edge) s t := by
  apply Agree.path
  intro i j edge
  by_cases ne : i = j
  · subst i; simp
  have p : Chordless M.P i [j] j := .cons (.one _) (by simp [ne]) edge (by simp)
  have nz : M.B [i,j] i j ≠ 0 := p.nonzero (M.solves p.valid.1 p.valid.2)
  have u := visible i j ne edge
  have eq := pairs i j ne
  have swap := M.symmB [i,j] p.valid.1 i List.mem_cons_self j p.valid.2
  simp only [loss, form, total, ↓reduceIte, ← swap, sym j i] at eq
  have prod : M.B [i,j] i j * U i j ≠ 0 :=
    fun z => u ((Field.of_mul_eq_zero z).resolve_left nz)
  grind

end Inverses

private def masks : List ι → List (ι → Bool)
  | [] => [fun _ => false]
  | i :: l => masks l ++ (masks l).map (flip i)

private theorem outside {s : ι → Bool} {l : List ι} (hs : s ∈ masks l)
    {i : ι} (hi : i ∉ l) : s i = false := by
  induction l generalizing s with
  | nil => simp [masks] at hs; rw [hs]
  | cons k l ih =>
    simp only [List.mem_cons, _root_.not_or] at hi
    rw [masks, List.mem_append] at hs
    rcases hs with h | h
    · exact ih h hi.2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      simp [flip, Ne.symm hi.1, ih ht hi.2]

private theorem map_distinct {α β : Type} {l : List α} (nd : l.Nodup)
    {f : α → β} (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      exact fresh ((inj x (List.mem_cons_of_mem _ hx) i List.mem_cons_self eq) ▸ hx)
    · exact ih tail (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private theorem masks_count {l : List ι} (nd : l.Nodup) :
    (masks l).Nodup ∧ (masks l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [masks]
  | cons i l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨dist, count⟩ := ih tail
    rw [masks, List.nodup_append]
    refine ⟨⟨dist, map_distinct dist ?_, ?_⟩, ?_⟩
    · intro s _ t _ eq
      funext k
      have := congrFun eq k
      by_cases h : i = k <;> simpa [flip, h] using this
    · intro s hs t ht eq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have := congrFun eq i
      simp [outside hs fresh, flip, outside hx fresh] at this
    · rw [List.length_append, List.length_map, count, List.length_cons, Nat.pow_succ]
      omega

private def strings : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (strings n).map (false :: ·) ++ (strings n).map (true :: ·)

private theorem strings_length (n : Nat) : (strings n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [strings, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

private theorem mem_strings (l : List Bool) : l ∈ strings l.length := by
  induction l with
  | nil => simp [strings]
  | cons b l ih =>
    cases b <;> simp [strings, ih]

/-- A fixed-length answer transcript determining the losses needs at
least one bit per nonroot vertex. In a finite graph take `free` to omit
one root per component. This covers adaptive questions with transcripts
padded to their worst-case length. -/
theorem Inverses.answer_bound (M : Inverses ι F) (U : ι → ι → F)
    (sym : ∀ i j, U i j = U j i)
    (visible : ∀ i j, i ≠ j → M.edge i j → U i j ≠ 0)
    (free : List ι) (nd : free.Nodup)
    (anchors : ∀ i ∈ free, ∃ j, j ∉ free ∧ Reach M.edge i j)
    (answer : (ι → Bool) → List Bool) (n : Nat)
    (length : ∀ s, (answer s).length = n)
    (determines : ∀ s t, answer s = answer t →
      ∀ i j, i ≠ j → M.loss U [i,j] s = M.loss U [i,j] t) :
    free.length ≤ n := by
  obtain ⟨distinct, count⟩ := masks_count nd
  have inj : ((masks free).map answer).Nodup := by
    apply map_distinct distinct
    intro s hs t ht eq
    have same := M.pairs_determine U sym visible (determines s t eq)
    funext i
    by_cases h : i ∈ free
    · obtain ⟨j, hj, path⟩ := anchors i h
      have bit := same i j path
      rw [outside hs hj, outside ht hj] at bit
      cases a : s i <;> cases b : t i <;> simp_all
    · rw [outside hs h, outside ht h]
  have sub : (masks free).map answer ⊆ strings n := by
    intro a ha
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    rw [← length s]
    exact mem_strings _
  have bound := inj.length_le_of_subset sub
  rw [List.length_map, count, strings_length] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end Trace

section Lift

variable {ι : Type} {e r : ι → ι → Prop}

private theorem join {i j k : ι} (h : Reach e i j) (g : Reach e j k) : Reach e i k := by
  induction h with
  | here => exact g
  | step edge _ ih => exact .step edge (ih g)

private theorem backwards (sym : ∀ i j, e i j → e j i)
    {i j : ι} (h : Reach e i j) : Reach e j i := by
  induction h with
  | here => exact .here _
  | step edge _ ih => exact join ih (.step (sym _ _ edge) (.here _))

/-- The vertex bit is the diagonal sign. On an edge, r says whether
the two nonzero matrix entries have the same sign. -/
def Step (e r : ι → ι → Prop) (x y : ι × Bool) : Prop :=
  e x.1 y.1 ∧ (x.2 = y.2 ↔ r x.1 y.1)

private theorem extend_bit (r : ι → ι → Prop) (x : ι × Bool) (i : ι)
    (h : e x.1 i) : ∃ b, Step e r x (i,b) := by
  by_cases a : r x.1 i
  · exact ⟨x.2, h, by simp [a]⟩
  · exact ⟨!x.2, h, by simp [a]⟩

private theorem to_walk {α : Type} {E : α → α → Prop} {x y : α}
    (h : Reach E x y) :
    ∃ (n : Nat) (p : Nat → α), p 0 = x ∧ p n = y ∧
      ∀ k, k < n → E (p k) (p (k+1)) := by
  induction h with
  | here i => exact ⟨0, fun _ => i, rfl, rfl, by simp⟩
  | @step i j k edge _ ih =>
    obtain ⟨n, p, start, finish, walk⟩ := ih
    refine ⟨n+1, fun x => match x with | 0 => i | m+1 => p m, rfl, finish, ?_⟩
    intro m hm
    cases m with
    | zero => exact (show E i (p 0) by rw [start]; exact edge)
    | succ m => exact walk m (by omega)

/-- On simple chordless cycles, propagation of the relative signs
returns the initial sign. This is the input from determinant expansion.
The one-edge and two-edge cases are automatic for a simple undirected
graph with symmetric labels. -/
def CycleCheck (e r : ι → ι → Prop) : Prop :=
  ∀ (n : Nat) (p : Nat → ι × Bool),
    (∀ k, k < n → Step e r (p k) (p (k+1))) →
    (p 0).1 = (p n).1 →
    (∀ i j, i < j → j < n → (p i).1 ≠ (p j).1) →
    (∀ i j, i+1 < j → j < n → j-i+1 < n → ¬e (p i).1 (p j).1) →
    (p 0).2 = (p n).2

/-- Cut a repeated vertex or a chord. For the latter, closing the
shorter segment backwards first checks the sign of the shortcut. -/
theorem CycleCheck.all_walks (test : CycleCheck e r) (sym : ∀ i j, e i j → e j i)
    (rs : ∀ i j, e i j → (r i j ↔ r j i)) (n : Nat) (p : Nat → ι × Bool)
    (walk : ∀ k, k < n → Step e r (p k) (p (k+1)))
    (closed : (p 0).1 = (p n).1) : (p 0).2 = (p n).2 := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have bypass (i b : Nat) (lt : i < b) (hb : b < n)
        (edge : Step e r (p i) (p (b+1))) : (p 0).2 = (p n).2 := by
      let q := fun k => if k ≤ i then p k else p (k + (b-i))
      have start : q 0 = p 0 := by simp [q]
      have finish : q (n - (b-i)) = p n := by
        simp [q, show ¬ n - (b-i) ≤ i by omega, show n - (b-i) + (b-i) = n by omega]
      rw [← start, ← finish]
      apply ih (n-(b-i)) (by omega) q _ (by rw [start, finish]; exact closed)
      intro k hk
      by_cases a : k < i
      · simp only [q, ite_eq_left (show k ≤ i by omega), ite_eq_left (show k+1 ≤ i by omega)]
        exact walk k (by omega)
      by_cases d : k = i
      · subst k
        simpa [q, show ¬ i + 1 ≤ i by omega, show i + 1 + (b-i) = b+1 by omega] using edge
      simp only [q, ite_eq_right (show ¬ k ≤ i by omega), ite_eq_right (show ¬ k+1 ≤ i by omega)]
      rw [show k+1+(b-i) = k+(b-i)+1 by omega]
      exact walk _ (by omega)
    by_cases ok : (p 0).2 = (p n).2
    · exact ok
    apply test n p walk closed
    · intro i j lt hj rep
      have eq := ih (j-i) (by omega) (fun k => p (i+k))
        (fun k hk => walk (i+k) (by omega)) (by simpa [show i+(j-i) = j by omega] using rep)
      simp only [Nat.add_zero, show i+(j-i) = j by omega] at eq
      have same : p i = p j := Prod.ext rep eq
      exact ok (bypass i j lt hj (by rw [same]; exact walk j hj))
    · intro i j lt hj small edge
      obtain ⟨b, back⟩ := extend_bit r (p j) (p i).1 (sym _ _ edge)
      let q := fun k => if k ≤ j-i then p (i+k) else ((p i).1, b)
      have start : q 0 = p i := by simp [q]
      have finish : q (j-i+1) = ((p i).1, b) := by simp [q, show ¬ j-i+1 ≤ j-i by omega]
      have short : ∀ k, k < j-i+1 → Step e r (q k) (q (k+1)) := by
        intro k hk
        by_cases last : k = j-i
        · subst k
          rw [finish]
          simpa [q, show i+(j-i) = j by omega] using back
        simp only [q, ite_eq_left (show k ≤ j-i by omega), ite_eq_left (show k+1 ≤ j-i by omega)]
        exact walk (i+k) (by omega)
      have bit := ih (j-i+1) small q short (by rw [start, finish])
      rw [start, finish] at bit
      have link : Step e r (p i) (p j) := by
        refine ⟨edge, ?_⟩
        change (p i).2 = b at bit
        rw [bit, eq_comm, rs _ _ edge]
        exact back.2
      exact ok (bypass i (j-1) (by omega) (by omega) (by rwa [show j-1+1 = j by omega]))

private theorem lift_path (r : ι → ι → Prop) {i j : ι} (h : Reach e i j)
    (b : Bool) : ∃ c, Reach (Step e r) (i,b) (j,c) := by
  induction h generalizing b with
  | here => exact ⟨b, .here _⟩
  | @step i k j edge _ ih =>
    obtain ⟨d, link⟩ := extend_bit r (i,b) k edge
    obtain ⟨c, path⟩ := ih d
    exact ⟨c, .step link path⟩

/-- Assign signs from a common representative of each component.
The two possible signs over the same vertex cannot be connected,
by the closed-walk result. -/
theorem CycleCheck.signs (test : CycleCheck e r) (sym : ∀ i j, e i j → e j i)
    (rs : ∀ i j, e i j → (r i j ↔ r j i)) :
    ∃ s : ι → Bool, ∀ i j, e i j → (s i = s j ↔ r i j) := by
  have inv : ∀ x y, Step e r x y → Step e r y x := by
    intro x y h
    exact ⟨sym _ _ h.1, (eq_comm.trans h.2).trans (rs _ _ h.1)⟩
  have nonempty (i : ι) : ∃ j, Reach e i j := ⟨i, .here _⟩
  let root := fun i => Classical.choose (nonempty i)
  have constant (i j : ι) (h : e i j) : root i = root j := by
    have same : Reach e i = Reach e j := funext fun _ =>
      propext ⟨fun p => .step (sym _ _ h) p, fun p => .step h p⟩
    have pick (a b : ι → Prop) (ha : ∃ k, a k) (hb : ∃ k, b k) (eq : a = b) :
        Classical.choose ha = Classical.choose hb := by subst b; rfl
    exact pick _ _ (nonempty i) (nonempty j) same
  have reach (i : ι) : ∃ c, Reach (Step e r) (root i,false) (i,c) :=
    lift_path r (backwards sym (Classical.choose_spec (nonempty i))) false
  let s := fun i => Classical.choose (reach i)
  refine ⟨s, ?_⟩
  intro i j h
  have left : Reach (Step e r) (root i,false) (i,s i) := Classical.choose_spec (reach i)
  have right : Reach (Step e r) (root j,false) (j,s j) := Classical.choose_spec (reach j)
  rw [constant i j h] at left
  obtain ⟨b, link⟩ := extend_bit r (i,s i) j h
  have loop := join (backwards inv right) (join left (.step link (.here _)))
  obtain ⟨n, p, start, finish, walk⟩ := to_walk loop
  have eq := test.all_walks sym rs n p walk (by rw [start, finish])
  rw [start, finish] at eq
  change s j = b at eq
  rw [eq]
  exact link.2

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

/-- Product of successive entries along the first n edges. -/
def edgeProduct (G : ι → ι → F) (v : Nat → ι) : Nat → F
  | 0 => 1
  | n+1 => edgeProduct G v n * G (v n) (v (n+1))

private theorem mul_sign (x a b : F) (s t u : Bool) (eq : t = u ↔ b = a)
    (sign : b = a ∨ b = -a) :
    (if s = t then x else -x) * b = if s = u then x * a else -(x * a) := by
  have chain : ∀ i j k : Bool, (i = k ↔ ((i = j) ↔ (j = k))) := by decide
  have := chain s t u
  grind

private theorem close_sign (a b : F) (s t : Bool) (nz : a ≠ 0)
    (prod : a = b) (eq : b = if s = t then a else -a) : s = t := by
  grind

/-- The diagonal sign orbit from singleton and pair minors and the
products on simple chordless cycles of length at least three. -/
theorem diagonal_signs (G H : ι → ι → F)
    (gs : ∀ i j, G i j = G j i) (hs : ∀ i j, H i j = H j i)
    (diag : ∀ i, G i i = H i i)
    (pairs : ∀ i j, i ≠ j →
      G i i * G j j - G i j * G j i = H i i * H j j - H i j * H j i)
    (cycles : ∀ (n : Nat) (v : Nat → ι), 3 ≤ n → v 0 = v n →
      (∀ k, k < n → G (v k) (v (k+1)) ≠ 0) →
      (∀ i j, i < j → j < n → v i ≠ v j) →
      (∀ i j, i+1 < j → j < n → j-i+1 < n → G (v i) (v j) = 0) →
      edgeProduct G v n = edgeProduct H v n) :
    ∃ s : ι → Bool, ∀ i j, H i j = if s i = s j then G i j else -G i j := by
  let edge := fun i j => i ≠ j ∧ G i j ≠ 0
  let same := fun i j => H i j = G i j
  have mag (i j : ι) : H i j = G i j ∨ H i j = -G i j := by
    by_cases ne : i = j
    · subst j; exact Or.inl (diag i).symm
    have eq := pairs i j ne
    rw [diag i, diag j, gs j i, hs j i] at eq
    clear pairs gs hs cycles diag
    have z : (H i j - G i j) * (H i j + G i j) = 0 := by grind
    rcases Field.of_mul_eq_zero z with a | b <;> grind
  have rev (i j : ι) (h : edge i j) : edge j i := ⟨Ne.symm h.1, by rw [gs]; exact h.2⟩
  have sym (i j : ι) (_ : edge i j) : same i j ↔ same j i := by
    unfold same
    rw [gs i j, hs i j]
  have check : CycleCheck edge same := by
    intro n p walk closed distinct clean
    let v := fun k => (p k).1
    have prod : edgeProduct G v n = edgeProduct H v n := by
      by_cases long : 3 ≤ n
      · apply cycles n v long closed (fun k hk => (walk k hk).1.2) distinct
        intro i j lt hj shorter
        exact Classical.byContradiction fun nz =>
          clean i j lt hj shorter ⟨distinct i j (by omega) hj, nz⟩
      have close : v 0 = v n := closed
      match n with
      | 0 => rfl
      | 1 => exact False.elim ((walk 0 (by decide)).1.1 close)
      | 2 =>
        simp only [edgeProduct, ← close, gs (v 1) (v 0), hs (v 1) (v 0)]
        clear pairs gs hs cycles diag
        rcases mag (v 0) (v 1) with a | b <;> grind
      | _+3 => omega
    have prop (m : Nat) (hm : m ≤ n) : edgeProduct G v m ≠ 0 ∧
        edgeProduct H v m = if (p 0).2 = (p m).2 then edgeProduct G v m else -edgeProduct G v m := by
      induction m with
      | zero => simp [edgeProduct]; grind
      | succ k ih =>
        obtain ⟨nz, eq⟩ := ih (by omega)
        have edgeNZ : G (v k) (v (k+1)) ≠ 0 := (walk k (by omega)).1.2
        have rel : (p k).2 = (p (k+1)).2 ↔ H (v k) (v (k+1)) = G (v k) (v (k+1)) :=
          (walk k (by omega)).2
        refine ⟨fun z => edgeNZ ((Field.of_mul_eq_zero z).resolve_left nz), ?_⟩
        rw [edgeProduct, edgeProduct, eq]
        exact mul_sign _ _ _ _ _ _ rel (mag _ _)
    obtain ⟨nz, eq⟩ := prop n (Nat.le_refl n)
    exact close_sign _ _ _ _ nz prod eq
  obtain ⟨s, ok⟩ := check.signs rev sym
  refine ⟨s, ?_⟩
  intro i j
  by_cases ne : i = j
  · subst j; simp [diag]
  by_cases zero : G i j = 0
  · have a := mag i j
    rcases a with a | a <;> simp [a, zero, show -(0 : F) = 0 by grind]
  have h : s i = s j ↔ H i j = G i j := ok i j ⟨ne, zero⟩
  have a := mag i j
  split
  · exact h.mp ‹_›
  · exact a.resolve_left (fun eq => ‹¬s i = s j› (h.mpr eq))

end Lift
end LatticeFiltration.NeuralSigns
