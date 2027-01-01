import Persistence.Index
import Persistence.Scaling
import Persistence.FiniteIncidence

/-!
CCXXIX §5. A basis of a normalized grade fixes an integral chart on
the original grade. At every chain prefix, normalizing by the original
grade's scale yields precisely the preimage of the observed residual.
-/
noncomputable section
namespace Persistence.FiniteIncidence
open Module Submodule LatticeFiltration FlagRepresentatives

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Submodule ℤ E} {n p : ℕ}

def shapeChart (b : Basis (Fin n) ℤ (shape G)) : (Fin n → ℤ) ≃ₗ[ℤ] G :=
  b.equivFun.symm.trans (dilateEquiv G (shapeScale_pos G)).symm

def shapeMap (b : Basis (Fin n) ℤ (shape G)) : (Fin n → ℤ) →ₗ[ℤ] E :=
  G.subtype.comp (shapeChart b).toLinearMap

theorem shapeMap_scale (b : Basis (Fin n) ℤ (shape G)) (x : Fin n → ℤ) :
    shapeScale G • shapeMap b x = (b.equivFun.symm x : E) :=
  congrArg Subtype.val ((dilateEquiv G (shapeScale_pos G)).apply_symm_apply (b.equivFun.symm x))

variable [DiscreteTopology G] [Fact p.Prime]

/-- Equality of actual sublattices, including the two ends of the chain. -/
theorem observed_dilate (b : Basis (Fin n) ℤ (shape G)) (L : Chain p n) (k : ℕ) :
    dilate (shapeScale G) (realize (shapeMap b) (state k L.val)) =
      preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun (observe (prime p) L) k) := by
  ext x
  rw [mem_dilate]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [shapeMap_scale,observed_preimage,b.equivFun.apply_symm_apply]
  · intro hx
    let y : shape G := ⟨x,(preimage_between (Fact.out : p.Prime) _).upper hx⟩
    refine ⟨shapeMap b (b.equivFun y),⟨_,(observed_preimage b L k y).mp hx,rfl⟩,?_⟩
    rw [shapeMap_scale,b.equivFun.symm_apply_apply]

theorem observed_between (b : Basis (Fin n) ℤ (shape G)) (L : Chain p n) (k : ℕ) :
    Between G (realize (shapeMap b) (state k L.val)) p := by
  refine ⟨(Fact.out : p.Prime).pos,?_,?_⟩
  · intro x hx
    rw [← smul_mem_dilate (shapeScale_pos G),observed_dilate,smul_comm]
    exact (preimage_between (Fact.out : p.Prime) _).lower _ ⟨x,hx,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (shapeChart b x).property

variable [IsZLattice ℝ G]

theorem observed_incoming (b : Basis (Fin n) ℤ (shape G)) (L : Chain p n) (k : ℕ)
    (pos : 0 < finrank ℝ E) :
    incoming (realize (shapeMap b) (state k L.val)) ⊤ =
      incoming (preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun
        (observe (prime p) L) k)) ⊤ + slope G ⊥ ⊤ := by
  have d := observed_between b L k
  have := discrete_sub d.upper
  have := d.lattice
  rw [← observed_dilate, incoming_dilate _ (shapeScale_pos G) pos,log_shapeScale]
  ring

theorem observed_outgoing (b : Basis (Fin n) ℤ (shape G)) (L : Chain p n) (k : ℕ)
    (pos : 0 < finrank ℝ E) :
    outgoing (realize (shapeMap b) (state k L.val)) ⊥ =
      outgoing (preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun
        (observe (prime p) L) k)) ⊥ + slope G ⊥ ⊤ := by
  have d := observed_between b L k
  have := discrete_sub d.upper
  have := d.lattice
  rw [← observed_dilate, outgoing_dilate _ (shapeScale_pos G) pos,log_shapeScale]
  ring

end Persistence.FiniteIncidence
