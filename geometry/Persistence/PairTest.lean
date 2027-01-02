import Persistence.StageLaw

/-! CCXXX §§4 and 7. A single left drop and a prescribed right basis.
Read deletion prefixes by reversing the stored insertion word. -/
noncomputable section
namespace Persistence.Pair
open Module Submodule FiniteIncidence LatticeFiltration FlagRepresentatives

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Submodule ℤ E} {k : ℕ}

def passes (b : Basis (Fin k) ℤ S) (gap : ℝ) (p : ℕ) [Fact p.Prime]
    (w : List ℕ) (L : PrimeFlags.ChainTuple p ![1,k]) : Prop :=
  ∀ t ≤ w.length, (w.reverse.take t).count 0 = 1 →
    Real.logb 2 p - gap <
      outgoing (preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun
        (history (prime p) L 1) ((w.reverse.take t).count 1))) ⊥

end Persistence.Pair
