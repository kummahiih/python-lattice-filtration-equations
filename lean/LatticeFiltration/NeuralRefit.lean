import LatticeFiltration.NeuralHierarchy

/-!
Finite-sample least squares and the reverse Schur sweep for pruning.

The rows indexed by N are arbitrary observations. The moment is the
unnormalized Gram, so a nonempty empirical mean divides all losses by
the same count. Extra rows may be appended, for instance to represent
a diagonal penalty on the change in weights. The recursion below also
handles a zero pivot by skipping its projection. It is an executable
specification, without an assertion about evaluation time.
-/

namespace LatticeFiltration.NeuralRefit
open Lean.Grind Std

variable {R : Type} [Field R] {ι ω μ : Type}

def total : List ι → (ι → R) → R
  | [], _ => 0
  | i :: l, f => f i + total l f

def mix (l : List ι) (w : ι → R) (x : ι → ω → R) (t : ω) : R :=
  total l fun i => w i * x i t

def dot (N : List ω) (x y : ω → R) : R :=
  total N fun t => x t * y t

private theorem congr_total {l : List ι} {f g : ι → R}
    (h : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, total, h _ List.mem_cons_self,
      ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))]

private theorem zero_total {l : List ι} {f : ι → R}
    (h : ∀ i ∈ l, f i = 0) : total l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, h _ List.mem_cons_self,
      ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))]
    grind

private theorem mix_cons (l : List ι) (i : ι) (w : ι → R) (x : ι → ω → R) (t : ω) :
    mix (i::l) w x t = w i * x i t + mix l w x t := rfl

private theorem mix_sub {l : List ι} {a b d : ι → R} (c : R) (x : ι → ω → R)
    (h : ∀ j ∈ l, d j = a j - c * b j) (t : ω) :
    mix l d x t = mix l a x t - c * mix l b x t := by
  induction l with
  | nil => simp only [mix, total]; grind
  | cons i l ih =>
    rw [mix_cons, mix_cons, mix_cons, h _ List.mem_cons_self,
      ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))]
    grind

private theorem symm (N : List ω) (x y : ω → R) : dot N x y = dot N y x :=
  congr_total fun _ _ => CommSemiring.mul_comm _ _

private theorem linear (N : List ω) (x y z : ω → R) (c : R) :
    dot N x (fun t => y t - c * z t) = dot N x y - c * dot N x z := by
  induction N with
  | nil => simp only [dot, total]; grind
  | cons t N ih =>
    simp only [dot, total] at *
    grind

private theorem dot_mix (N : List ω) (l : List ι) (w : ι → R) (x : ι → ω → R)
    (y : ω → R) : dot N y (mix l w x) = total l (fun i => w i * dot N y (x i)) := by
  induction l with
  | nil =>
    rw [total]
    exact zero_total (fun _ _ => by simp only [mix, total]; grind)
  | cons i l ih =>
    have step : mix (i :: l) w x = fun t => mix l w x t - (-w i) * x i t := by
      funext t
      rw [mix_cons]
      grind
    rw [step, linear, ih, total]
    grind

variable (N : List ω) (x : ι → ω → R)

/-- For a previously eliminated suffix, remove the component of a target
along the next residual predictor. Division by zero returns zero. -/
def project (y u : ω → R) (t : ω) : R :=
  y t - dot N y u / dot N u u * u t

def residual : List ι → (ω → R) → ω → R
  | [], y => y
  | i :: l, y => project N (residual l y) (residual l (x i))

/-- Retained coefficients obtained by unwinding the same projections. -/
def fit [DecidableEq ι] : List ι → (ω → R) → ι → R
  | [], _ => fun _ => 0
  | i :: l, y =>
    let u := residual N x l (x i)
    let c := dot N (residual N x l y) u / dot N u u
    fun j => if j = i then c else fit l y j - c * fit l (x i) j

theorem reconstruction [DecidableEq ι] {l : List ι} (nd : l.Nodup)
    (y : ω → R) (t : ω) :
    residual N x l y t = y t - mix l (fit N x l y) x t := by
  induction l generalizing y with
  | nil => simp only [residual, mix, total]; grind
  | cons i l ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    let u := residual N x l (x i)
    let c := dot N (residual N x l y) u / dot N u u
    have head : fit N x (i::l) y i = c := by rw [fit]; simp [c, u]
    have rest : ∀ j ∈ l, fit N x (i::l) y j = fit N x l y j - c * fit N x l (x i) j := by
      intro j hj
      have ne : j ≠ i := by grind
      rw [fit]
      simp [ne, c, u]
    rw [mix_cons, head, mix_sub c x rest, residual]
    change residual N x l y t - c * residual N x l (x i) t = _
    rw [ih tail y, ih tail (x i)]
    grind


/-- Orthogonality to the retained predictors makes any fitted component
invisible in this inner product. -/
private theorem remove [DecidableEq ι] {l : List ι} (nd : l.Nodup)
    (z y : ω → R) (orth : ∀ i ∈ l, dot N z (x i) = 0) :
    dot N z (residual N x l y) = dot N z y := by
  have eq : residual N x l y = fun t => y t - 1 * mix l (fit N x l y) x t := by
    funext t
    rw [reconstruction N x nd, Semiring.one_mul]
  have zero : dot N z (mix l (fit N x l y) x) = 0 := by
    rw [dot_mix]
    exact zero_total (fun i hi => by rw [orth i hi, Semiring.mul_zero])
  rw [eq, linear, zero]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem nonneg {l : List ι} {f : ι → R}
    (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ total l f := by
  induction l with
  | nil => exact le_refl _
  | cons i l ih =>
    have head := h i List.mem_cons_self
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [total]
    grind

theorem dot_nonneg (u : ω → R) : 0 ≤ dot N u u :=
  nonneg (fun t _ => by have : 0 ≤ u t ^ 2 := OrderedRing.sq_nonneg; grind)

private theorem zero_dot (y u : ω → R) (h : dot N u u = 0) : dot N y u = 0 := by
  induction N with
  | nil => rfl
  | cons t N ih =>
    have a := dot_nonneg N u
    have b : 0 ≤ u t ^ 2 := OrderedRing.sq_nonneg
    change u t * u t + dot N u u = 0 at h
    have z : u t = 0 := by
      exact (Field.of_mul_eq_zero (show u t * u t = 0 by grind)).elim id id
    change y t * u t + dot N y u = 0
    rw [ih (by grind), z]
    grind

private theorem project_zero (y u : ω → R) : dot N (project N y u) u = 0 := by
  unfold project
  rw [symm, linear, symm N u y]
  by_cases z : dot N u u = 0
  · have := zero_dot N y u z
    grind
  · rw [Field.div_mul_cancel z]
    grind

theorem normal [DecidableEq ι] {l : List ι} (nd : l.Nodup)
    (y : ω → R) : ∀ j ∈ l, dot N (residual N x l y) (x j) = 0 := by
  induction l generalizing y with
  | nil => simp
  | cons i l ih =>
    have tail := (List.nodup_cons.mp nd).2
    let u := residual N x l (x i)
    let r := residual N x l y
    have rest : ∀ j ∈ l, dot N (project N r u) (x j) = 0 := by
      intro j hj
      rw [symm]
      unfold project
      rw [linear, symm N (x j) r, symm N (x j) u, ih tail y j hj, ih tail (x i) j hj]
      grind
    intro j hj
    rw [residual]
    rcases List.mem_cons.mp hj with eq | hj
    · subst j
      rw [← remove N x tail (project N r u) (x i) rest]
      exact project_zero N r u
    · exact rest j hj

/-- Schur update with total division. The zero-pivot convention agrees
with the residualization even for linearly dependent inputs. -/
def step (G : ι → ι → R) (i j k : ι) : R :=
  G j k - G j i / G i i * G k i

def sweep : List ι → ι → ι → R
  | [] => fun j k => dot N (x j) (x k)
  | i :: l => step (sweep l) i

theorem schur (l : List ι) (j k : ι) :
    sweep N x l j k = dot N (residual N x l (x j)) (residual N x l (x k)) := by
  induction l generalizing j k with
  | nil => rfl
  | cons i l ih =>
    let u := residual N x l (x i)
    let y := residual N x l (x j)
    let z := residual N x l (x k)
    rw [sweep, step, ih, ih, ih, ih, residual, residual]
    change dot N y z - dot N y u / dot N u u * dot N z u =
      dot N (project N y u) (project N z u)
    have h := project_zero N y u
    unfold project at *
    rw [linear, h, symm N (fun t => y t - dot N y u / dot N u u * u t) z, linear, symm N z y]
    grind


variable [DecidableEq ι]

/-- Dot products with residuals may drop the fitted components in
either argument. -/
theorem orthogonal_projection {l : List ι} (nd : l.Nodup) (y z : ω → R) :
    dot N (residual N x l y) (residual N x l z) = dot N (residual N x l y) z :=
  remove N x nd _ _ (normal N x nd y)

/-- Error on a single output row for arbitrary retained coefficients. -/
def error (l : List ι) (y : ω → R) (a : ι → R) (t : ω) : R :=
  y t - mix l a x t

def square (u : ω → R) : R := dot N u u

/-- Exact, nonnegative gap to every competing fit. -/
theorem pythagoras {l : List ι} (nd : l.Nodup) (y : ω → R) (a : ι → R) :
    square N (error x l y a) = square N (residual N x l y)
      + square N (mix l (fun i => a i - fit N x l y i) x) := by
  let r := residual N x l y
  let c := fun i => a i - fit N x l y i
  let d := mix l c x
  have eq : error x l y a = fun t => r t - 1 * d t := by
    funext t
    unfold r d error
    rw [reconstruction N x nd,
      mix_sub (a := a) (b := fit N x l y) (d := c) 1 x (by intro j _; unfold c; grind)]
    grind
  have h : dot N r d = 0 := by
    unfold d
    rw [dot_mix]
    exact zero_total (fun j hj => by rw [normal N x nd y j hj, Semiring.mul_zero])
  rw [eq]
  unfold square
  rw [linear, symm N _ r, symm N _ d, linear, linear, symm N d r, h]
  change _ = dot N r r + dot N d d
  grind

/-- The residual Gram quadratic for the omitted terms. -/
def quad (D : List ι) (w : ι → R) (G : ι → ι → R) : R :=
  total D fun i => w i * total D fun j => w j * G i j

theorem residual_quad {l : List ι} (nd : l.Nodup) (D : List ι) (w : ι → R) :
    square N (residual N x l (mix D w x)) = quad D w (sweep N x l) := by
  let y := mix D w x
  rw [square, orthogonal_projection N x nd, dot_mix, quad]
  apply congr_total
  intro i _
  rw [← orthogonal_projection N x nd y (x i), symm N, orthogonal_projection N x nd]
  unfold y
  rw [dot_mix]
  congr 1
  apply congr_total
  intro j _
  rw [schur, orthogonal_projection N x nd]

/-- A competitor already retains the original weights on l and changes
them by b. Since b is arbitrary, this parametrizes all retained weights. -/
def loss (O : List μ) (D l : List ι) (W b : μ → ι → R) : R :=
  total O (fun j => square N (error x l (mix D (W j) x) (b j)))

def gain (D l : List ι) (W : μ → ι → R) (j : μ) : ι → R :=
  fit N x l (mix D (W j) x)

def cost (O : List μ) (D l : List ι) (W : μ → ι → R) : R :=
  total O (fun j => quad D (W j) (sweep N x l))

def weightGram (O : List μ) (W : μ → ι → R) (i k : ι) : R :=
  total O fun j => W j i * W j k

def contract (D : List ι) (B G : ι → ι → R) : R :=
  total D fun i => total D fun k => B i k * G i k

section Contraction
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι]

private theorem total_add (D : List ι) (f g : ι → R) :
    total D (fun i => f i + g i) = total D f + total D g := by
  induction D with
  | nil => simp only [total]; grind
  | cons i D ih => rw [total, ih, total, total]; grind

private theorem total_factor (D : List ι) (f : ι → R) (a : R) :
    total D (fun k => a * f k) = a * total D f := by
  induction D with
  | nil => simp only [total]; grind
  | cons k D ih => rw [total, ih, total]; grind

/-- Precompute the weight Gram once. Each boundary then needs one
entrywise contraction of the dropped block with the residual Gram. -/
theorem contraction (O : List μ) (D l : List ι) (W : μ → ι → R) :
    contract D (weightGram O W) (sweep N x l) = cost N x O D l W := by
  induction O with
  | nil =>
    unfold contract cost
    simp only [total]
    exact zero_total fun i _ => zero_total fun k _ => by
      simp only [weightGram, total]; grind
  | cons j O ih =>
    unfold cost at *
    rw [total, ← ih]
    unfold quad contract
    rw [← total_add]
    apply congr_total
    intro i _
    rw [← total_factor, ← total_add]
    apply congr_total
    intro k _
    simp only [weightGram, total]
    grind

end Contraction

theorem optimum (O : List μ) (D : List ι) {l : List ι} (nd : l.Nodup)
    (W b : μ → ι → R) :
    loss N x O D l W (gain N x D l W) = cost N x O D l W ∧
    cost N x O D l W ≤ loss N x O D l W b := by
  constructor
  · apply congr_total
    intro j _
    have eq : error x l (mix D (W j) x) (gain N x D l W j) =
        residual N x l (mix D (W j) x) :=
      funext (fun t => (reconstruction N x nd _ t).symm)
    rw [eq, residual_quad N x nd]
  · unfold cost loss
    induction O with
    | nil => exact le_refl _
    | cons j O ih =>
      rw [total, total, pythagoras N x nd, residual_quad N x nd]
      have h := dot_nonneg N (mix l (fun i => b j i - gain N x D l W j i) x)
      unfold gain at h
      unfold square at *
      grind

/-- One reversal of any deletion order supplies the exact optima at
all budgets. A sweep on each shorter suffix is one Schur update from
the next suffix, with no supplied inverse or rank assumption. -/
theorem all_budgets (O : List μ) {order : List ι} (nd : order.Nodup)
    (W : μ → ι → R) (r : Nat) (b : μ → ι → R) :
    let D := order.take r
    let l := order.drop r
    loss N x O D l W (gain N x D l W) = cost N x O D l W ∧
    cost N x O D l W ≤ loss N x O D l W b := by
  have tail : (order.drop r).Nodup := by
    have split : (order.take r ++ order.drop r).Nodup := by rw [List.take_append_drop]; exact nd
    exact (List.nodup_append.mp split).2.1
  exact optimum N x O (order.take r) tail W b



section Layer

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι] in
private theorem mix_perm {I J : List ι} (h : I.Perm J) (a : ι → R) :
    mix I a x = mix J a x := by
  funext t
  induction h with
  | nil => rfl
  | cons i _ ih => rw [mix_cons, mix_cons, ih]
  | swap i j I => rw [mix_cons, mix_cons, mix_cons, mix_cons]; grind
  | trans _ _ left right => exact left.trans right

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι] in
private theorem mix_append (D l : List ι) (w : ι → R) (t : ω) :
    mix (D ++ l) w x t = mix D w x t + mix l w x t := by
  induction D with
  | nil => simp only [List.nil_append, mix, total]; grind
  | cons i D ih => rw [List.cons_append, mix_cons, mix_cons, ih]; grind

/-- The actual matrix after adding the fitted correction on the retained inputs.
Only its columns in l are used. -/
def refit (D l : List ι) (W : μ → ι → R) (j : μ) (i : ι) : R :=
  W j i + gain N x D l W j i

/-- Sum of squared differences between the full layer and a layer
evaluated on the retained coordinates with weights V. -/
def distortion (O : List μ) (I l : List ι) (W V : μ → ι → R) : R :=
  total O fun j => square N (fun t => mix I (W j) x t - mix l (V j) x t)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq ι] in
private theorem loss_eq (O : List μ) {I D l : List ι} (split : (D ++ l).Perm I)
    (W V b : μ → ι → R) (change : ∀ j i, b j i = V j i - W j i) :
    distortion N x O I l W V = loss N x O D l W b := by
  apply congr_total
  intro j _
  apply congrArg (square N)
  funext t
  rw [← mix_perm x split, mix_append, error,
    mix_sub (a := V j) (b := W j) (d := b j) 1 x (by intro i _; rw [change]; grind)]
  grind

/-- Any permutation splitting the columns into deleted and retained
blocks gives the same refitting guarantee in the original coordinates. -/
theorem full_optimum (O : List μ) {I D l : List ι} (nd : I.Nodup)
    (split : (D ++ l).Perm I) (W V : μ → ι → R) :
    distortion N x O I l W (refit N x D l W) = cost N x O D l W ∧
    cost N x O D l W ≤ distortion N x O I l W V := by
  have tail := (List.nodup_append.mp (split.symm.nodup nd)).2.1
  let b := fun j i => V j i - W j i
  rw [loss_eq N x O split W (refit N x D l W) (gain N x D l W)
      (by intro j i; unfold refit; grind), loss_eq N x O split W V b (fun _ _ => rfl)]
  exact optimum N x O D tail W b

/-- Permuting either the eliminated or the retained labels does not
change the minimum, even though the recursion uses ordered lists. -/
theorem cost_perm (O : List μ) {D E l k : List ι} (nd : l.Nodup)
    (h : D.Perm E) (p : l.Perm k) (W : μ → ι → R) :
    cost N x O D l W = cost N x O E k W := by
  have eq (b : μ → ι → R) : loss N x O D l W b = loss N x O E k W b := by
    apply congr_total
    intro i _
    apply congrArg (square N)
    funext t
    rw [error, error, mix_perm x h, mix_perm x p]
  have first := optimum N x O D nd W (gain N x E k W)
  have last := optimum N x O E (p.nodup nd) W (gain N x D l W)
  exact le_antisymm (le_trans first.2 (le_of_eq ((eq _).trans last.1)))
    (le_trans last.2 (le_of_eq ((eq _).symm.trans first.1)))

end Layer

section Groups
open NeuralHierarchy

variable {γ : Type} [DecidableEq γ] (O : List μ) (I : List ι)
  (label : ι → γ) (W : μ → ι → R)

/-- Every input column has a group. The path budget counts groups. -/
def dropped (D : List γ) := I.filter fun i => decide (label i ∈ D)
def kept (D : List γ) := I.filter fun i => !decide (label i ∈ D)

def groupCost (D : List γ) : R :=
  cost N x O (dropped I label D) (kept I label D) W

def groupFit (D : List γ) : μ → ι → R :=
  refit N x (dropped I label D) (kept I label D) W

theorem group_optimum (nd : I.Nodup) (D : List γ) (V : μ → ι → R) :
    distortion N x O I (kept I label D) W (groupFit N x I label W D) =
      groupCost N x O I label W D ∧
    groupCost N x O I label W D ≤ distortion N x O I (kept I label D) W V :=
  full_optimum N x O nd (List.filter_append_perm (fun i => decide (label i ∈ D)) I) W V

variable [DecidableLE R]

/-- End-to-end empirical guard for two given group paths. It returns a
nested family. At each budget its fitted layer minimizes distortion for
its retained columns and does at least as well as every choice of weights
on the baseline's retained columns. All paths use the same calibration
sample and original layer. No held-out claim is made. -/
theorem guarded (nd : I.Nodup) {X : List γ} {F S : Nat → List γ}
    (f : Chain X F) (s : Chain X S) :
    let c := groupCost N x O I label W
    let P := splice X.length c F S
    Chain X P ∧ ∀ r, r ≤ X.length → ∀ V : μ → ι → R,
      distortion N x O I (kept I label (P r)) W (groupFit N x I label W (P r)) = c (P r) ∧
      c (P r) ≤ distortion N x O I (kept I label (P r)) W V ∧
      c (P r) ≤ distortion N x O I (kept I label (S r)) W V := by
  intro c P
  refine ⟨splice_chain c f s, ?_⟩
  intro r hr V
  have own := group_optimum N x O I label W nd (P r) V
  have baseline := group_optimum N x O I label W nd (S r) V
  exact ⟨own.1, own.2, le_trans (splice_le c F S hr) baseline.2⟩


/-- Record the prefix set of T in the common enumeration X. -/
def path (X T : List γ) (r : Nat) : List γ :=
  X.filter fun i => decide (i ∈ T.take r)

omit [DecidableEq γ] in
private theorem increasing {p q : γ → Bool} (h : ∀ i, p i = true → q i = true) (X : List γ) :
    (X.filter p).Sublist (X.filter q) := by
  induction X with
  | nil => exact List.Sublist.refl _
  | cons i X ih =>
    rw [List.filter_cons, List.filter_cons]
    split
    · rename_i test
      simp only [h i test, ite_true]
      exact ih.cons_cons i
    · split
      · exact ih.cons i
      · exact ih

theorem path_perm {X T : List γ} (nd : X.Nodup) (perm : T.Perm X) (r : Nat) :
    (path X T r).Perm (T.take r) := by
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nd)
    ((List.take_sublist r T).nodup (perm.symm.nodup nd))).mpr
  intro i
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨perm.mem_iff.mp (List.mem_of_mem_take h), h⟩⟩

theorem path_chain {X T : List γ} (nd : X.Nodup) (perm : T.Perm X) :
    Chain X (path X T) := by
  constructor
  · intro r hr
    rw [(path_perm nd perm r).length_eq, List.length_take, perm.length_eq, Nat.min_eq_left hr]
  · intro r _
    apply increasing
    intro i hi
    simp only [decide_eq_true_eq] at hi ⊢
    exact (List.take_sublist_take_left (show r ≤ r+1 by omega)).subset hi
  · apply List.filter_eq_self.mpr
    intro i hi
    rw [List.take_of_length_le (le_of_eq perm.length_eq)]
    exact decide_eq_true (perm.mem_iff.mpr hi)

/-- Accept two raw lists of group labels. X is the baseline order and
T is the proposed order. -/
def guardedPath (X T : List γ) : Nat → List γ :=
  splice X.length (groupCost N x O I label W) (path X T) (fun r => X.take r)

/-- For any permutation of the baseline order, the algorithm defines
one nested group path. At each budget its deletion set is the prefix set
of one input order. Its refit minimizes the empirical objective on this
set and dominates all refits on the baseline set. -/
theorem guarded_orders (nd : I.Nodup) {X T : List γ} (distinct : X.Nodup)
    (perm : T.Perm X) :
    let P := guardedPath N x O I label W X T
    Chain X P ∧ ∀ r, r ≤ X.length →
      ((P r).Perm (T.take r) ∨ P r = X.take r) ∧
      ∀ V : μ → ι → R,
        let fitted := distortion N x O I (kept I label (P r)) W (groupFit N x I label W (P r))
        fitted = groupCost N x O I label W (P r) ∧
        fitted ≤ distortion N x O I (kept I label (P r)) W V ∧
        fitted ≤ distortion N x O I (kept I label (X.take r)) W V := by
  intro P
  have result := guarded N x O I label W nd (path_chain distinct perm) (prefixes X)
  refine ⟨result.1, ?_⟩
  intro r hr
  constructor
  · unfold P guardedPath splice
    split
    · exact .inl (path_perm distinct perm r)
    · exact .inr rfl
  · intro V fitted
    have h := result.2 r hr V
    have eq : fitted = groupCost N x O I label W (P r) := h.1
    exact ⟨eq, le_trans (le_of_eq eq) h.2.1, le_trans (le_of_eq eq) h.2.2⟩

end Groups
end LatticeFiltration.NeuralRefit
