import Persistence.FirstLossRadius
import Persistence.ShortReduction

/-! CCXXX §8. An extra section misses every selected short line after
reduction, even when the displayed vectors have nonunit integral index. -/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation FiniteIncidence LatticeFiltration
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {k n p : ℕ} [Fact p.Prime] {v : Fin k → M} {δ : ℝ}

theorem Config.basis_mod (c : Config n v U δ) (cut : (k:ℝ) * δ < Real.logb 2 p) :
    ∃ b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M), ∀ i, b i = reduce p (v i) := by
  have li := ShortLines.independent_mod c.normal (Fact.out : p.Prime) c.nonneg
    (by rwa [c.rank]) c.independent c.length
  have top : span (ZMod p) (Set.range fun i => reduce p (v i)) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card li,Fintype.card_fin,Module.finrank_baseChange,ZLattice.rank ℝ M,c.rank]
  exact ⟨Basis.mk li top.ge,fun i => by rw [Basis.coe_mk]⟩

omit [IsZLattice ℝ M] in
theorem Config.separate (c : Config n v U δ) (cut : (k:ℝ) * δ < Real.logb 2 p) (i : Fin k) :
    reduce p (v i) ∉ (inside M U).baseChange (ZMod p) := by
  let W := (inside M U).baseChange (ZMod p)
  let N := preimageGrade W
  let L := ℝ ∙ (v i : E)
  have hp := (Fact.out : p.Prime)
  have d : Between M N p := preimage_between hp W
  have := discrete_sub d.upper
  have inc : sect M U ≤ N := d.reduce_section.mp (preimage_residual hp W).ge
  obtain ⟨hu,eq⟩ := cost_restrict d.upper inc c.full
  intro hit
  have mem := d.residual (v i)
  rw [preimage_residual hp] at mem
  have hl : Minimal N δ L := ShortLines.short_minimal (mem.mp hit)
    (c.independent.ne_zero i) (c.length i)
  have full := hl.1.sup hu
  have price : cost N (L ⊔ U) ≤ δ * dim (L ⊔ U) := by linarith only [hl.add hu,eq,c.price]
  have orig := d.full.mpr full
  have same := (cheap_unchanged c.normal d hp c.nonneg (by rwa [c.rank]) orig price).1
  have sub : (inside M (L ⊔ U)).baseChange (ZMod p) ≤ W :=
    (d.reduce_section.mpr same).trans (preimage_residual hp W).le
  have r := finrank_mono sub
  unfold W at r
  rw [reduction_rank orig hp,reduction_rank c.full hp] at r
  have equal := eq_of_le_of_finrank_eq le_sup_right
    (le_antisymm (finrank_mono le_sup_right) r)
  apply c.miss i
  rw [equal]
  exact mem_sup_left (mem_span_singleton_self _)

omit [DiscreteTopology M] [IsZLattice ℝ M] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [InnerProductSpace ℝ E] in
theorem code_axis (b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M)) (i : Fin k) :
    code b.equivFun (b i) = AdaptiveFlags.axis i := by
  funext j
  rw [code_apply,Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · simp [AdaptiveFlags.axis,h]
  simp [AdaptiveFlags.axis,h,Ne.symm h]

theorem Config.axis (c : Config n v U δ)
    (b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M)) (hb : ∀ i, b i = reduce p (v i))
    (F : AdaptiveFlags.Flag (Fin p) k) (h : ℕ)
    (hit : ∃ i, F.val h (AdaptiveFlags.axis i)) :
    outgoing (preimageGrade (residualSpace b.equivFun F h)) ⊥ ≤ δ := by
  obtain ⟨i,hi⟩ := hit
  let W := residualSpace b.equivFun F h
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp W
  have := discrete_sub d.upper
  have := d.lattice
  have mem := d.residual (v i)
  rw [preimage_residual hp,← hb i,residual_mem] at mem
  rw [code_axis] at mem
  exact (Deformation.vector_bound (mem.mp hi) (c.independent.ne_zero i)).trans (c.short i)

end Persistence.FirstLoss
