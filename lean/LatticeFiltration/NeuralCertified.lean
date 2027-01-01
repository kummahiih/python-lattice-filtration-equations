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

end LatticeFiltration.NeuralCertified
