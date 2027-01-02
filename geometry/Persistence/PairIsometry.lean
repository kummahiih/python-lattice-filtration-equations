import Persistence.PairTest

/-! Changing the ambient realization of a normalized grade by an isometry.
The same integral coordinates give the same first slope at every prefix. -/
noncomputable section
namespace Persistence.Pair
open Module Submodule Adaptation FiniteIncidence LatticeFiltration FlagRepresentatives

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : Submodule ℤ E} {N : Submodule ℤ F} {e : E ≃ₗᵢ[ℝ] F}

def Maps (e : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ E) (N : Submodule ℤ F) : Prop :=
  ∀ x, e x ∈ N ↔ x ∈ M

def image (e : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ E) :=
  M.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)

theorem maps_image (e : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ E) : Maps e M (image e M) :=
  fun x => ⟨by rintro ⟨y,hy,eq⟩; exact e.injective eq ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

namespace Maps
variable (h : Maps e M N)
include h

theorem symm : Maps e.symm N M := fun y => by
  rw [← h,e.apply_symm_apply]

def transport (h : Maps e M N) : M ≃ₗ[ℤ] N where
  toFun x := ⟨e x,(h _).mpr x.2⟩
  invFun y := ⟨e.symm y,(h.symm _).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e (x : E) (y : E))
  map_smul' a x := Subtype.ext (map_zsmul e a (x : E))

theorem discrete [DiscreteTopology M] : DiscreteTopology N := by
  apply DiscreteTopology.of_continuous_injective (f := h.transport.symm)
  · exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  · exact h.transport.symm.injective

theorem coe_image : (N : Set F) = e '' (M : Set E) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (h x).trans ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,eq⟩; exact e.injective eq ▸ hy⟩

theorem lattice [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] :
    IsZLattice ℝ N := by
  constructor
  rw [h.coe_image]
  change span ℝ (e.toLinearEquiv.toLinearMap '' (M : Set E)) = ⊤
  rw [← map_span,IsZLattice.span_top,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

theorem sections (U : Submodule ℝ E) :
    Maps e (sect M U) (sect N (U.map e.toLinearEquiv.toLinearMap)) :=
  fun x => and_congr (h x) ⟨by rintro ⟨y,hy,eq⟩; exact e.injective eq ▸ hy,
    fun hx => ⟨x,hx,rfl⟩⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [DiscreteTopology M] [DiscreteTopology N] {U : Submodule ℝ E}

theorem cost_map (hu : Full M U) :
    Full N (U.map e.toLinearEquiv.toLinearMap) ∧
      cost N (U.map e.toLinearEquiv.toLinearMap) = cost M U := by
  classical
  have full : Full N (U.map e.toLinearEquiv.toLinearMap) := by
    rw [Full,(h.sections U).coe_image]
    change span ℝ (e.toLinearEquiv.toLinearMap '' (sect M U : Set E)) = _
    rw [← map_span,hu]
  refine ⟨full,?_⟩
  let b := Module.Free.chooseBasis ℤ (sect M U)
  have eq : vol N (U.map e.toLinearEquiv.toLinearMap) ^ 2 = vol M U ^ 2 := by
    rw [gram_vol full (b.map (h.sections U).transport),gram_vol hu b]
    congr 1
    exact Matrix.ext fun i j => e.inner_map_map _ _
  rw [pow_left_inj₀ full.vol_pos.le hu.vol_pos.le (by decide : 2 ≠ 0)] at eq
  rw [cost,cost,eq]

variable [IsZLattice ℝ M] [IsZLattice ℝ N]

omit [IsZLattice ℝ N] in
theorem normalized (hm : Normalized M) : Normalized N := by
  constructor
  · have eq := (h.cost_map full_top).2
    rwa [Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective,hm.unit] at eq
  · intro V hv
    rw [← (h.symm.cost_map hv).2]
    exact hm.nonneg (h.symm.cost_map hv).1

private theorem first_le (rank : (⊥ : Submodule ℝ E) < ⊤)
    (rank' : (⊥ : Submodule ℝ F) < ⊤) : outgoing N ⊥ ≤ outgoing M ⊥ := by
  obtain ⟨U,hu,lt,eq,_⟩ := outgoing_attained (M:=M) rank
  obtain ⟨_,_,_,_,best⟩ := outgoing_attained (M:=N) rank'
  obtain ⟨full,cost⟩ := h.cost_map hu
  have dim_eq := (U.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective).finrank_eq
  have nonzero : ⊥ < U.map e.toLinearEquiv.toLinearMap := by
    refine bot_lt_iff_ne_bot.mpr fun eq => ?_
    have a := finrank_lt_finrank_of_lt lt
    rw [eq,finrank_bot] at dim_eq
    rw [finrank_bot] at a
    exact a.ne dim_eq.symm
  refine (best _ full nonzero).trans_eq ?_
  rw [← eq,slope,slope,cost,cost_bot,cost_bot]
  simp only [dim,finrank_bot,dim_eq]

theorem observed {p k : ℕ} [Fact p.Prime] (b : Basis (Fin k) ℤ M)
    (L : Chain p k) (t : ℕ) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (rank' : (⊥ : Submodule ℝ F) < ⊤) :
    outgoing (preimageGrade (residualSpace
      ((b.map h.transport).baseChange (ZMod p)).equivFun (observe (prime p) L) t)) ⊥ =
    outgoing (preimageGrade (residualSpace
      (b.baseChange (ZMod p)).equivFun (observe (prime p) L) t)) ⊥ := by
  have d := preimage_between (Fact.out : p.Prime)
    (residualSpace (b.baseChange (ZMod p)).equivFun (observe (prime p) L) t)
  have d' := preimage_between (Fact.out : p.Prime)
    (residualSpace ((b.map h.transport).baseChange (ZMod p)).equivFun (observe (prime p) L) t)
  have := discrete_sub d.upper
  have := discrete_sub d'.upper
  have := d.lattice
  have := d'.lattice
  suffices hh : Maps e (preimageGrade (residualSpace
      (b.baseChange (ZMod p)).equivFun (observe (prime p) L) t))
      (preimageGrade (residualSpace
      ((b.map h.transport).baseChange (ZMod p)).equivFun (observe (prime p) L) t)) from
    le_antisymm (hh.first_le rank rank') (hh.symm.first_le rank' rank)
  intro x
  by_cases hx : x ∈ M
  · let y : M := ⟨x,hx⟩
    refine (observed_preimage _ L t (h.transport y)).trans ?_
    rw [observed_preimage _ L t y]
    apply Iff.of_eq
    apply congrArg (state t L.val).mem
    ext i
    simp [Basis.equivFun_apply]
  exact iff_of_false (fun a => hx ((h x).mp (d'.upper a))) (fun a => hx (d.upper a))

end Maps
end Persistence.Pair
