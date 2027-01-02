import Persistence.SmithBounds

/-! CCXXIX §3.2. The two adjusted secant extrema are attained on
actual full spans. For each rank the adjustment is constant, so a
finite union of score sublevels suffices. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} {V : Submodule ℝ E}

def upperMean (M : Submodule ℤ E) (t : Fin d → ℝ) (U V : Submodule ℝ E) :=
  slope M U V + largest t (finrank ℝ V - finrank ℝ U) / (dim V - dim U)

def lowerMean (M : Submodule ℤ E) (t : Fin d → ℝ) (U V : Submodule ℝ E) :=
  slope M U V + smallest t (finrank ℝ V - finrank ℝ U) / (dim V - dim U)

variable (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]

private theorem finite_by_rank (V : Submodule ℝ E) (q : ℕ → ℝ) :
    {T : Submodule ℝ E | Full M T ∧
      score M T (q (finrank ℝ T)) ≤ score M V (q (finrank ℝ T))}.Finite := by
  apply (Set.finite_iUnion (fun i : Fin (finrank ℝ E + 1) =>
    finite_better (M:=M) V (q i.val))).subset
  intro T h
  exact Set.mem_iUnion.mpr ⟨⟨finrank ℝ T,Nat.lt_succ_of_le T.finrank_le⟩,h⟩

theorem upper_attained (t : Fin d → ℝ) (lo : ⊥ < V) :
    ∃ U, Full M U ∧ U < V ∧
      ∀ T, Full M T → T < V → upperMean M t T V ≤ upperMean M t U V := by
  let a := upperMean M t ⊥ V
  let S := {T : Submodule ℝ E | Full M T ∧ T < V ∧ a ≤ upperMean M t T V}
  have fin : S.Finite := by
    refine (finite_by_rank M V (fun r => a -
      largest t (finrank ℝ V - r) / (dim V - r))).subset ?_
    rintro T ⟨full,lt,good⟩
    exact ⟨full,(slope_right lt _).mp (sub_le_iff_le_add.mpr good)⟩
  obtain ⟨U,hU,best⟩ := Set.exists_max_image S (fun T => upperMean M t T V) fin
    ⟨⊥,full_bot,lo,le_rfl⟩
  refine ⟨U,hU.1,hU.2.1,fun T ht lt => ?_⟩
  rcases le_total a (upperMean M t T V) with ge|le
  · exact best T ⟨ht,lt,ge⟩
  exact le.trans hU.2.2

theorem lower_attained (t : Fin d → ℝ) (hi : V < ⊤) :
    ∃ W, Full M W ∧ V < W ∧
      ∀ T, Full M T → V < T → lowerMean M t V W ≤ lowerMean M t V T := by
  let a := lowerMean M t V ⊤
  let S := {T : Submodule ℝ E | Full M T ∧ V < T ∧ lowerMean M t V T ≤ a}
  have fin : S.Finite := by
    refine (finite_by_rank M V (fun r => a -
      smallest t (r - finrank ℝ V) / (r - dim V))).subset ?_
    rintro T ⟨full,lt,good⟩
    exact ⟨full,(slope_left lt _).mp (le_sub_iff_add_le.mpr good)⟩
  obtain ⟨W,hW,best⟩ := Set.exists_min_image S (lowerMean M t V) fin
    ⟨⊤,full_top,hi,le_rfl⟩
  refine ⟨W,hW.1,hW.2.1,fun T ht lt => ?_⟩
  rcases le_total (lowerMean M t V T) a with le|ge
  · exact best T ⟨ht,lt,le⟩
  exact hW.2.2.trans ge

end Persistence.Smith
