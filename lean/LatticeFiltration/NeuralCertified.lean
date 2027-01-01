import LatticeFiltration.NeuralReach
import LatticeFiltration.NeuralBuckets
import LatticeFiltration.NeuralVolume
import LatticeFiltration.NeuralTransfer
import LatticeFiltration.NeuralCost

/-! Complete specification of group pruning over ordered fields.
The caller supplies the input columns, the layer, the grouping, the
column scales and a scalar logarithmic map. No cost table, permutation,
factorization, or choice of volume witnesses is an input. -/

namespace LatticeFiltration.NeuralCertified
open Std Lean.Grind NeuralGroupFlag NeuralCalibration NeuralRefinement
  NeuralRefit NeuralHierarchy NeuralBuckets NeuralVolume

variable {n : Nat} {R ι ω μ : Type} [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLT R]
  [DecidableEq R] [DecidableEq ι] [DecidableLE R]

/-- Group log volume uses scaled columns, while both paths are
evaluated on the original observations. The objective uses all output
rows. Increasing logarithmic maps include the half log used on squared
lengths. The positive residual hypothesis excludes dependent columns. -/
theorem prune (N : List ω) (x : ι → ω → R)
    (O : List μ) (I : List ι) (label : ι → Fin n) (W : μ → ι → R)
    (scale : ι → R) (φ : R → R) (nd : I.Nodup)
    (pos : Positive N (fun i t => scale i * x i t) I)
    (mono : ∀ a b, 0 < a → a ≤ b → φ a ≤ φ b)
    (log : ∀ a b, 0 < a → 0 < b → φ (a*b) = φ a + φ b)
    {w : R} (hw : 0 < w) :
    let C := costOf N (fun i t => scale i * x i t) φ I label
    let D := Mask.domain n w hw
    let S := compute D C (buckets n w)
    let T := order S
    let X := baseline N x O I label W
    let P := NeuralBuckets.run N x O I label W hw C
    T.Perm (List.finRange n) ∧ X.Perm (List.finRange n) ∧
    T.Pairwise (before (misses S)) ∧
    X.Pairwise (before (fun i => groupCost N x O I label W [i])) ∧
    (∀ A, A ∈ S ↔ ∃ p, Exposes D C p A) ∧
    (∀ A ∈ S, ∀ i, i ∈ T.take (size A) ↔ A.bit i = true) ∧
    Chain X P ∧ ∀ r, r ≤ n →
      ((P r).Perm (T.take r) ∨ P r = X.take r) ∧
      ∀ V : μ → ι → R,
        let fitted := distortion N x O I (kept I label (P r)) W (groupFit N x I label W (P r))
        fitted = groupCost N x O I label W (P r) ∧
        fitted ≤ distortion N x O I (kept I label (P r)) W V ∧
        fitted ≤ distortion N x O I (kept I label (X.take r)) W V :=
  run_spec N x O I label W nd hw _ (volume_submod nd pos mono log label hw)

/-- The two-pass selector from raw observations, with comparison against any fit on any safe two-order path. -/
theorem pruneBest (N : List ω) (x : ι → ω → R)
    (O : List μ) (I : List ι) (label : ι → Fin n) (W : μ → ι → R)
    (scale : ι → R) (φ : R → R) (nd : I.Nodup)
    (pos : Positive N (fun i t => scale i * x i t) I)
    (mono : ∀ a b, 0 < a → a ≤ b → φ a ≤ φ b)
    (log : ∀ a b, 0 < a → 0 < b → φ (a*b) = φ a + φ b)
    {w : R} (hw : 0 < w) :
    let C := costOf N (fun i t => scale i * x i t) φ I label
    let D := Mask.domain n w hw
    let S := compute D C (buckets n w)
    let T := order S
    let X := baseline N x O I label W
    let L := groupCost N x O I label W
    let F := path X T
    let Q := NeuralReach.best L F (fun i => X.take i) n
    (∀ A, A ∈ S ↔ ∃ p, Exposes D C p A) ∧
    (∀ A ∈ S, ∀ i, i ∈ T.take (size A) ↔ A.bit i = true) ∧
    NeuralReach.Safe X L F (fun i => X.take i) Q ∧
    ∀ r, r ≤ n → ∀ V : μ → ι → R,
      let fitted := distortion N x O I (kept I label (Q r)) W (groupFit N x I label W (Q r))
      fitted = L (Q r) ∧ fitted ≤ distortion N x O I (kept I label (Q r)) W V ∧
      ∀ P, NeuralReach.Safe X L F (fun i => X.take i) P →
        fitted ≤ distortion N x O I (kept I label (P r)) W V := by
  intro C D S T X L F Q
  obtain ⟨cand, base, _, _, exposed, stages, _⟩ :=
    prune N x O I label W scale φ nd pos mono log hw
  have distinct : X.Nodup := base.symm.nodup (List.nodup_finRange n)
  have f : Chain X F := path_chain distinct (cand.trans base.symm)
  have opt := NeuralReach.optimal L f (prefixes X)
  have len : X.length = n := base.length_eq.trans List.length_finRange
  change NeuralReach.Safe X L F _ (NeuralReach.best L F _ X.length) ∧
    ∀ P, NeuralReach.Safe X L F _ P → ∀ i, i ≤ X.length →
      L (NeuralReach.best L F _ X.length i) ≤ L (P i) at opt
  rw [len] at opt
  refine ⟨exposed, stages, opt.1, ?_⟩
  intro r hr V fitted
  have ev := group_optimum N x O I label W nd (Q r) V
  refine ⟨ev.1, le_trans (le_of_eq ev.1) ev.2, ?_⟩
  intro P hp
  exact le_trans (le_of_eq ev.1) (le_trans (opt.2 P hp r hr)
    (group_optimum N x O I label W nd (P r) V).2)

end LatticeFiltration.NeuralCertified
