import LatticeFiltration.NeuralRefit

/-! A conditional out-of-sample comparison for the fitted splice.
Each design may include normalization in the rows. No common sample
type or nonsingularity of the held-out design is required. -/

namespace LatticeFiltration.NeuralTransfer
open Lean.Grind Std NeuralHierarchy NeuralRefit

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {ι μ α β γ : Type}

section Rows
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem difference (I : List ι) (p : ι → Bool) (x : ι → α → R)
    (w v : ι → R) :
    (fun t => mix I w x t - mix (I.filter p) v x t) =
      mix I (fun i => w i - if p i then v i else 0) x := by
  funext t
  induction I with
  | nil => simp only [mix, total, List.filter_nil]; grind
  | cons i I ih =>
    unfold mix at *
    cases h : p i <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ite_true, total] <;> grind

/-- Row-wise second moment comparison lifts to the full output
distortion for every restriction and retained matrix. -/
theorem lift_design (N : List α) (x : ι → α → R) (T : List β) (z : ι → β → R)
    (O : List μ) (I : List ι) (p : ι → Bool) (W V : μ → ι → R) {l u : R}
    (design : ∀ a, l * square N (mix I a x) ≤ square T (mix I a z) ∧
                   square T (mix I a z) ≤ u * square N (mix I a x)) :
    l * distortion N x O I (I.filter p) W V ≤ distortion T z O I (I.filter p) W V ∧
    distortion T z O I (I.filter p) W V ≤ u * distortion N x O I (I.filter p) W V := by
  induction O with
  | nil => simp only [distortion, total]; grind
  | cons j O ih =>
    have h := design (fun i => W j i - if p i then V j i else 0)
    simp only [distortion, total, difference] at ih ⊢
    grind
end Rows

variable [DecidableEq ι] [DecidableEq γ] [DecidableLE R]

/-- At every budget, compare the actual calibration fit with any
weights on the competing path, evaluated on fresh observations.
Only a two-sided quadratic comparison on input coefficients is assumed. -/
theorem held_out (N : List α) (x : ι → α → R) (T : List β) (z : ι → β → R)
    (O : List μ) (I : List ι) (label : ι → γ) (W : μ → ι → R)
    (nd : I.Nodup) {X : List γ} {F S : Nat → List γ}
    (f : Chain X F) (s : Chain X S) {l u : R} (pl : 0 < l) (pu : 0 < u)
    (design : ∀ a, l * square N (mix I a x) ≤ square T (mix I a z) ∧
                   square T (mix I a z) ≤ u * square N (mix I a x)) :
    let c := groupCost N x O I label W
    let P := splice X.length c F S
    ∀ r, r ≤ X.length → ∀ V : μ → ι → R,
      let tested := distortion T z O I (kept I label (P r)) W (groupFit N x I label W (P r))
      let rival := distortion T z O I (kept I label (S r)) W V
      l * tested ≤ u * rival ∧ (u * c (P r) ≤ l * c (S r) → tested ≤ rival) := by
  intro c P r hr V tested rival
  have g := (guarded N x O I label W nd f s).2 r hr V
  have b := (group_optimum N x O I label W nd (S r) V).2
  have a : tested ≤ u * c (P r) := by
    unfold P c
    rw [← g.1]
    exact (lift_design N x T z O I _ W _ design).2
  have d : l * c (S r) ≤ rival :=
    le_trans (OrderedRing.mul_le_mul_of_nonneg_left b (le_of_lt pl))
      (lift_design N x T z O I _ W _ design).1
  have le : c (P r) ≤ c (S r) := splice_le c F S hr
  have p := OrderedRing.mul_le_mul_of_nonneg_left
    (le_trans a (OrderedRing.mul_le_mul_of_nonneg_left le (le_of_lt pu))) (le_of_lt pl)
  have q := OrderedRing.mul_le_mul_of_nonneg_left d (le_of_lt pu)
  exact ⟨le_trans (by rw [CommSemiring.mul_left_comm]; exact p) q, fun margin =>
    le_trans (le_trans a margin) d⟩

section Rigidity

/-- At each step along S there is no different, equally good or better
one-group extension. This is a local hypothesis, with no global optima. -/
def StrictGreedy (X : List γ) (loss : List γ → R) (S : Nat → List γ) : Prop :=
  ∀ j, j < X.length → ∀ A : List γ, A.Sublist X → (S j).Sublist A →
    A.length = j+1 → loss A ≤ loss (S (j+1)) → A = S (j+1)

/- This obstruction applies to every nested rule satisfying the
pointwise guarantee, even a rule that inspects all layers and budgets. -/
omit [DecidableEq γ] [DecidableLE R] [Field R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] in
theorem rigid {X : List γ} {S Q : Nat → List γ} {loss : List γ → R}
    (s : Chain X S) (q : Chain X Q) (greedy : StrictGreedy X loss S)
    (wins : ∀ r, r ≤ X.length → loss (Q r) ≤ loss (S r)) :
    ∀ r, r ≤ X.length → Q r = S r := by
  intro r hr
  induction r with
  | zero =>
    have hq := List.eq_nil_of_length_eq_zero (q.size 0 (Nat.zero_le _))
    have hs := List.eq_nil_of_length_eq_zero (s.size 0 (Nat.zero_le _))
    exact hq.trans hs.symm
  | succ j ih =>
    have prev := q.step j hr
    rw [ih (by omega)] at prev
    exact greedy j hr _ (q.valid hr) prev (q.size _ hr) (wins _ hr)

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem no_change {X : List γ} {F S : Nat → List γ} (loss : List γ → R)
    (f : Chain X F) (s : Chain X S) (greedy : StrictGreedy X loss S) :
    ∀ r, r ≤ X.length → splice X.length loss F S r = S r :=
  rigid s (splice_chain loss f s) greedy fun _ h => splice_le loss F S h

end Rigidity
end LatticeFiltration.NeuralTransfer
