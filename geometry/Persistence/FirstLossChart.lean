import Persistence.PairAmbient
import Persistence.LeftDrop
import Persistence.Chart
import Persistence.WordCount

/-! CCXXX §8. The comparison basis need exist only modulo p.
Right translation on matrices preserves multiplicities of actual
flags and thus all the skew lifts at every insertion word. -/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation FiniteIncidence LatticeFiltration AdaptiveFlags FlagRepresentatives
open PrimeFlags (ChainTuple Schedule Count AmbientEvent)
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {k p : ℕ} [Fact p.Prime] {δ : ℝ}

def judge (e : FiniteIncidence.Coord p k (ZMod p ⊗[ℤ] M)) (δ : ℝ)
    (u : List ℕ) (F : Flags (Fin p) ![1,k]) :=
  ∀ h, u = Pair.deletion k h →
    δ < outgoing (preimageGrade (residualSpace e (F 1) h)) ⊥

def test (e : FiniteIncidence.Coord p k (ZMod p ⊗[ℤ] M)) (δ : ℝ)
    (w : List ℕ) (L : ChainTuple p ![1,k]) :=
  judge e δ w.reverse (history (prime p) L)

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem chart_no_more (e f : FiniteIncidence.Coord p k (ZMod p ⊗[ℤ] M)) (δ : ℝ) :
    PrimeFlags.NoMore (AmbientEvent (prime p) (test e δ)) (AmbientEvent (prime p) (test f δ)) := by
  let c : ∀ i : Fin 2, Change (Mat p (![1,k] i)) :=
    Fin.cases (Change.refl _) (fun i => Fin.cases (chartChange f e) (fun a => Fin.elim0 a) i)
  apply compare_history (judge e δ) (judge f δ) (productChange c)
  intro w X good h eq
  let A : Mat p k := X 1
  change δ < outgoing (preimageGrade (residualSpace f (toFlag A) h)) ⊥
  rw [residual_chart f e]
  exact good h eq

theorem chart_counts (b : Basis (Fin k) ℤ M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (e : FiniteIncidence.Coord p k (ZMod p ⊗[ℤ] M)) (δ : ℝ) {a : ℕ}
    (ca : Count (AmbientEvent (prime p) (test e δ)) a) :
    Count (AmbientEvent (prime p) (Pair.passes b (Real.logb 2 p - δ) p)) a := by
  let f := (b.baseChange (ZMod p)).equivFun
  obtain ⟨_,_,cx,cy,le⟩ := chart_no_more e f δ
  obtain ⟨_,_,cz,ct,ge⟩ := chart_no_more f e δ
  have eq := le_antisymm le ((cy.unique cz).le.trans (ge.trans (ct.unique cx).le))
  rw [ca.unique cx,eq]
  have iff (w : List ℕ) (hw : Schedule [1,k] w) (L : ChainTuple p ![1,k]) :
      test f δ w L ↔ Pair.passes b (Real.logb 2 p - δ) p w L := by
    constructor
    · intro yes
      obtain ⟨h,_,eq⟩ := Pair.form hw
      rw [Pair.at_left _ _ rank L eq,sub_sub_cancel]
      exact yes h eq
    intro yes h eq
    rw [Pair.at_left _ _ rank L eq,sub_sub_cancel] at yes
    exact yes
  apply cy.congr
  intro z
  exact ⟨by rintro ⟨w,hw,L,yes,h⟩; exact ⟨w,hw,L,(iff w hw L).mp yes,h⟩,
    by rintro ⟨w,hw,L,yes,h⟩; exact ⟨w,hw,L,(iff w hw L).mpr yes,h⟩⟩

end Persistence.FirstLoss
