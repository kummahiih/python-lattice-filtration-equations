import LatticeFiltration.NeuralGroupFlag
import LatticeFiltration.NeuralRefit

/-!
Submodularity of grouped log volumes via orthogonal projection.
The sample columns may already incorporate the positive channel scales.
The scalar map on positive squared lengths can be half the natural
logarithm. Only its order and product laws are needed. Identification
with a log determinant is a separate geometric argument.
-/
namespace LatticeFiltration.NeuralVolume
open Lean.Grind Std NeuralGroupFlag NeuralCalibration NeuralRefit

variable {ι ω R : Type} {n : Nat} [Field R] (N : List ω) (x : ι → ω → R)

def pivot (A : List ι) (i : ι) : R :=
  square N (residual N x A (x i))

private theorem reorder {A B : List ι} (h : A.Perm B) (a : ι → R) :
    mix A a x = mix B a x := by
  funext t
  unfold mix
  induction h with
  | nil => rfl
  | cons i _ ih => rw [total, total, ih]
  | swap i j I => rw [total, total, total, total]; grind
  | trans _ _ left right => exact left.trans right

private theorem extend (p : ι → Bool) (a : ι → R) (B : List ι) :
    mix B (fun j => if p j then a j else 0) x = mix (B.filter p) a x := by
  funext t
  unfold mix
  induction B with
  | nil => rfl
  | cons i B ih =>
    rw [List.filter_cons, total, ih]
    cases h : p i <;> simp only [h, Bool.false_eq_true, ite_false, ite_true, total] <;> grind

variable [DecidableEq ι] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Every fit on a smaller set can be reproduced by zero extension to a
larger set. Pythagoras then gives monotonicity of the residual energy. -/
theorem diminishing {A B : List ι} (na : A.Nodup) (nb : B.Nodup)
    (sub : A ⊆ B) (i : ι) : pivot N x B i ≤ pivot N x A i := by
  let p := fun j => decide (j ∈ A)
  have perm : (B.filter p).Perm A := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nb) na).mpr
    intro j
    simp only [p, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  let b := fun j => if p j then fit N x A (x i) j else 0
  have eq : error x B (x i) b = residual N x A (x i) := by
    funext t
    unfold error b
    rw [extend, reorder x perm, reconstruction N x na]
  have h := pythagoras N x nb (x i) b
  rw [eq] at h
  have nn := dot_nonneg N (mix B (fun j => b j - fit N x B (x i) j) x)
  unfold pivot square at *
  grind

/-- It suffices to check strict positivity after regressing each
individual column on every other column. -/
def Positive (I : List ι) : Prop :=
  ∀ i ∈ I, 0 < pivot N x (I.filter fun j => decide (j ≠ i)) i

variable {N x} {I : List ι}

theorem Positive.on_subset (pos : Positive N x I) (nd : I.Nodup)
    {A : List ι} {i : ι} (na : (i :: A).Nodup) (sub : i :: A ⊆ I) :
    0 < pivot N x A i := by
  obtain ⟨absent, tail⟩ := List.nodup_cons.mp na
  apply lt_of_lt_of_le (pos i (sub List.mem_cons_self))
  apply diminishing N x tail (List.filter_sublist.nodup nd)
  intro j hj
  exact List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ hj), _root_.decide_eq_true (by grind)⟩

variable (N x) (φ : R → R)

/-- Add the new columns from right to left, projecting each off the
fixed base and the columns already added. -/
def increments (A : List ι) : List ι → R
  | [] => 0
  | i :: T => φ (pivot N x (T ++ A) i) + increments A T

def columns (I : List ι) (label : ι → Fin n) (A : Mask n) :=
  I.filter fun i => A.bit (label i)

def added (I : List ι) (label : ι → Fin n) (A B : Mask n) :=
  I.filter fun i => B.bit (label i) && !(A.bit (label i))

def Expansion (I : List ι) (label : ι → Fin n) (C : Mask n → R) : Prop :=
  ∀ A B, A ≤ B → C B - C A =
    increments N x φ (columns I label A) (added I label A B)

variable {N x φ} {label : ι → Fin n}

private theorem decreasing (nd : I.Nodup) (pos : Positive N x I)
    (mono : ∀ a b, 0 < a → a ≤ b → φ a ≤ φ b)
    {A B : List ι} (ab : A ⊆ B) (T : List ι)
    (na : (T ++ A).Nodup) (nb : (T ++ B).Nodup) (sub : T ++ B ⊆ I) :
    increments N x φ B T ≤ increments N x φ A T := by
  induction T with
  | nil => exact le_refl _
  | cons i T ih =>
    have sa := (List.nodup_cons.mp na).2
    have sb := (List.nodup_cons.mp nb).2
    have tail := ih sa sb (fun {_} h => sub (List.mem_cons_of_mem _ h))
    have hit : T ++ A ⊆ T ++ B := by
      intro j hj
      rcases List.mem_append.mp hj with left | right
      · exact List.mem_append.mpr (.inl left)
      · exact List.mem_append.mpr (.inr (ab right))
    have head := mono _ _ (pos.on_subset nd nb sub) (diminishing N x sa sb hit i)
    rw [increments, increments]
    change φ (pivot N x (T ++ B) i) ≤ φ (pivot N x (T ++ A) i) at head
    clear mono
    grind

omit [DecidableEq ι] in
theorem split (nd : I.Nodup) {A B : Mask n} (ab : A ≤ B) :
    (added I label A B ++ columns I label A).Perm (columns I label B) := by
  have distinct : (added I label A B ++ columns I label A).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup nd, List.filter_sublist.nodup nd, ?_⟩
    intro i hi j hj eq
    subst j
    simp only [added, columns, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
    grind
  apply (List.perm_ext_iff_of_nodup distinct (List.filter_sublist.nodup nd)).mpr
  intro i
  have h := ab (label i)
  simp only [added, columns, List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  grind

/-- Expansion along nested pairs suffices. Both comparisons add the
same new columns to nested predictor sets. -/
theorem submod (nd : I.Nodup) (pos : Positive N x I)
    (mono : ∀ a b, 0 < a → a ≤ b → φ a ≤ φ b)
    {C : Mask n → R} (expand : Expansion N x φ I label C) {w : R} (hw : 0 < w) :
    Submod (Mask.domain n w hw) C := by
  intro A B
  have lo : Mask.inter A B ≤ A := fun _ h => (Bool.and_eq_true _ _ |>.mp h).1
  have hi : B ≤ Mask.union A B := fun i h => by simp [Mask.union, h]
  have left := split (label := label) nd lo
  have right := split (label := label) nd hi
  have same : added I label (Mask.inter A B) A = added I label B (Mask.union A B) := by
    unfold added
    congr 1
    funext i
    simp only [Mask.inter, Mask.union]
    cases A.bit (label i) <;> cases B.bit (label i) <;> rfl
  rw [same] at left
  change C (Mask.union A B) - C B ≤ C A - C (Mask.inter A B)
  rw [expand _ _ hi, expand _ _ lo, same]
  apply decreasing nd pos mono _
    _ (left.symm.nodup (List.filter_sublist.nodup nd))
    (right.symm.nodup (List.filter_sublist.nodup nd))
    (List.Subset.trans right.subset List.filter_sublist.subset)
  intro i h
  have t := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨t.1, (Bool.and_eq_true _ _ |>.mp t.2).2⟩


omit [DecidableEq ι] in
/-- The diagonal of the reverse Schur sweep is the squared projection
length in the empirical metric. -/
theorem diagonal (N : List ω) (x : ι → ω → R) (A : List ι) (i : ι) :
    sweep N x A i i = pivot N x A i :=
  schur N x A i i

omit [DecidableEq ι] in
private theorem pivot_step {A : List ι} {i : ι} (j : ι) (hi : 0 < pivot N x A i) :
    pivot N x (i :: A) j * pivot N x A i =
      pivot N x A j * pivot N x A i - (sweep N x A j i)^2 := by
  rw [← diagonal, sweep, step, diagonal, diagonal]
  have h : sweep N x A j i / pivot N x A i * pivot N x A i = sweep N x A j i :=
    Field.div_mul_cancel (by grind)
  have := congrArg (fun t => t * sweep N x A j i) h
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι] in
private theorem dot_symm (N : List ω) (u v : ω → R) : dot N u v = dot N v u := by
  induction N with
  | nil => rfl
  | cons t N ih =>
    simp only [dot, total] at *
    grind

omit [DecidableEq ι] in
/-- Adjacent pivot products agree, without invoking determinants. -/
theorem exchange {A : List ι} {i j : ι}
    (hi : 0 < pivot N x A i) (hj : 0 < pivot N x A j) :
    pivot N x (i :: A) j * pivot N x A i =
      pivot N x (j :: A) i * pivot N x A j := by
  have eq : sweep N x A j i = sweep N x A i j := by
    rw [schur, schur, dot_symm]
  rw [pivot_step j hi, pivot_step i hj, eq, CommSemiring.mul_comm]

def volume (N : List ω) (x : ι → ω → R) (φ : R → R) : List ι → R
  | [] => 0
  | i :: l => φ (pivot N x l i) + volume N x φ l

/-- A fixed order per mask suffices. The sum uses projected columns
in reverse list order. -/
def costOf (N : List ω) (x : ι → ω → R) (φ : R → R)
    (I : List ι) (label : ι → Fin n) (A : Mask n) :=
  volume N x φ (columns I label A)

private theorem pivot_perm {A B : List ι} (nd : A.Nodup)
    (p : A.Perm B) (i : ι) : pivot N x A i = pivot N x B i :=
  le_antisymm (diminishing N x (p.nodup nd) nd p.symm.subset i)
    (diminishing N x nd (p.nodup nd) p.subset i)

/-- The log sum is independent of column order. The only scalar
identity used here is the logarithm law on positive factors. -/
theorem volume_perm (nd : I.Nodup) (pos : Positive N x I)
    (log : ∀ a b, 0 < a → 0 < b → φ (a*b) = φ a + φ b)
    {A B : List ι} (p : A.Perm B) (na : A.Nodup) (sub : A ⊆ I) :
    volume N x φ A = volume N x φ B := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    have tail := (List.nodup_cons.mp na).2
    rw [volume, volume, pivot_perm tail p i, ih tail (fun {_} h => sub (List.mem_cons_of_mem _ h))]
  | swap i j l =>
    have left := pos.on_subset nd na sub
    have hi := pos.on_subset nd (List.nodup_cons.mp na).2
      (fun {_} h => sub (List.mem_cons_of_mem _ h))
    have swap := List.Perm.swap i j l
    have node := swap.nodup na
    have incl := List.Subset.trans swap.symm.subset sub
    have right := pos.on_subset nd node incl
    have hj := pos.on_subset nd (List.nodup_cons.mp node).2
      (fun {_} h => incl (List.mem_cons_of_mem _ h))
    rw [volume, volume, volume, volume, ← Semiring.add_assoc,
      ← log _ _ left hi, exchange hi hj, log _ _ right hj, Semiring.add_assoc]
  | trans p q a b =>
    exact (a na sub).trans (b (p.nodup na) (List.Subset.trans p.symm.subset sub))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι] in
private theorem concat (A T : List ι) :
    volume N x φ (T ++ A) = increments N x φ A T + volume N x φ A := by
  induction T with
  | nil => simp only [List.nil_append, increments, AddCommMonoid.zero_add]
  | cons i T ih => rw [List.cons_append, volume, ih, increments, Semiring.add_assoc]

/-- Recover the nested expansion from a fixed order on each mask. -/
theorem expansion (nd : I.Nodup) (pos : Positive N x I)
    (log : ∀ a b, 0 < a → 0 < b → φ (a*b) = φ a + φ b)
    (label : ι → Fin n) : Expansion N x φ I label (costOf N x φ I label) := by
  intro A B ab
  have p := split (label := label) nd ab
  have eq := volume_perm nd pos log p.symm (List.filter_sublist.nodup nd) List.filter_sublist.subset
  unfold costOf
  rw [eq, concat]
  clear log
  grind

/-- Submodularity for the concrete sum of increasing log-pivot
increments, ready to supply the cost hypothesis of the grouped flag. -/
theorem volume_submod (nd : I.Nodup) (pos : Positive N x I)
    (mono : ∀ a b, 0 < a → a ≤ b → φ a ≤ φ b)
    (log : ∀ a b, 0 < a → 0 < b → φ (a*b) = φ a + φ b)
    (label : ι → Fin n) {w : R} (hw : 0 < w) :
    Submod (Mask.domain n w hw) (costOf N x φ I label) :=
  submod nd pos mono (expansion nd pos log label) hw

end LatticeFiltration.NeuralVolume
