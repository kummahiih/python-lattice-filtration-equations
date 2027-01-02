import Persistence.FirstLossIncidence
import Persistence.Pairing

/-!
CCXXX §8. Annihilator hits on the original histories. The equality
of counts with complementary-time primal tests is marginal only.
-/
noncomputable section
namespace Persistence.FirstLoss
open LatticeFiltration PrimeFlags FlagRepresentatives FiniteIncidence Module Submodule
open scoped TensorProduct

variable {p m u r : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

private theorem fiber_card {X : Type} {P : X → Prop} {n : ℕ} (h : Count P n) :
    {x | P x}.ncard = n := by
  classical
  obtain ⟨xs,nd,all,len⟩ := h
  have eq : {x | P x} = (xs.toFinset : Set X) := by
    ext x
    simp [all]
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd,len]

/-- At complementary times, a condition on an annihilator has the same
count as the corresponding condition on a residual of the dual space. -/
theorem annihilator_law (e : FiniteIncidence.Coord p m V)
    (f : FiniteIncidence.Coord p m (Module.Dual (ZMod p) V)) (hu : u ≤ m)
    (P : Submodule (ZMod p) (Module.Dual (ZMod p) V) → Prop) :
    {L : Chain p m | P (residualSpace e (observe (prime p) L) u).dualAnnihilator}.ncard =
      {L : Chain p m | P (residualSpace f (observe (prime p) L) (m-u))}.ncard := by
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_injective e.toLinearMap e.injective
  have : Finite V := Finite.of_injective e e.injective
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun U : Submodule (ZMod p) V => (U : Set V))
      (fun _ _ h => SetLike.coe_injective h)
  have size : finrank (ZMod p) V = m := by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  let S := fun U : Submodule (ZMod p) V => finrank (ZMod p) U = m-u ∧ P U.dualAnnihilator
  have c : Count S {U | S U}.ncard := by
    have fin := {U | S U}.toFinite
    refine ⟨fin.toFinset.toList,Finset.nodup_toList _,?_,?_⟩
    · intro U
      rw [Finset.mem_toList,Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [Finset.length_toList,Set.ncard_eq_toFinset_card _ fin]
  have first := c.fibers (Q:=fun U L => residualSpace e (observe (prime p) L) u = U)
    (fun U h => Payment.residual_count e U hu h.1) (fun _ _ _ _ _ a b => a.symm.trans b)
  have dim (U) (h : S U) : finrank (ZMod p) U.dualAnnihilator = m-(m-u) := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    rw [h.1,size] at d
    omega
  have second := c.fibers
    (Q:=fun U L => residualSpace f (observe (prime p) L) (m-u) = U.dualAnnihilator)
    (fun U h => Payment.residual_count f _ (Nat.sub_le _ _) (dim U h))
    (fun _ _ _ _ _ a b => Subspace.dualAnnihilator_inj.mp (a.symm.trans b))
  rw [Nat.sub_sub_self hu,mul_comm (flags p u)] at second
  refine (fiber_card (first.congr ?_)).trans (fiber_card (second.congr ?_)).symm
  · intro L
    constructor
    · rintro ⟨U,h,eq⟩
      rw [eq]
      exact h.2
    exact fun h => ⟨_,⟨residual_rank e _ hu,h⟩,rfl⟩
  intro L
  constructor
  · rintro ⟨U,h,eq⟩
    rw [eq]
    exact h.2
  intro h
  let R := residualSpace f (observe (prime p) L) (m-u)
  refine ⟨R.dualCoannihilator,⟨?_,?_⟩,?_⟩
  · have d := Subspace.finrank_add_finrank_dualCoannihilator_eq R
    have k : finrank (ZMod p) R = m-(m-u) := residual_rank f _ (Nat.sub_le _ _)
    omega
  · rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact h
  exact Subspace.dualCoannihilator_dualAnnihilator_eq.symm


/-- Dual hit bound for the perfect pairing given by the lattice
inner product. The test is at time u on the original chain. -/
theorem dual_hit_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    (e : FiniteIncidence.Coord p m (ZMod p ⊗[ℤ] M)) (hu : u ≤ m)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] dual M)) (rk : finrank (ZMod p) W = r) :
    ({L : Chain p m | W ≤ Persistence.annihilator
      (residualSpace e (observe (prime p) L) u)}.ncard : ℝ) ≤
      (flags p m : ℝ) / ((p:ℝ)^(m-u))^r := by
  let d := perfectPair M p
  let f := dualCoord e (LinearEquiv.refl (ZMod p) _)
  let Y := W.map d.toLinearMap
  have rank : finrank (ZMod p) Y = r :=
    (W.equivMapOfInjective d.toLinearMap d.injective).finrank_eq.symm.trans rk
  have eq (U : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
      W ≤ Persistence.annihilator U ↔ Y ≤ U.dualAnnihilator :=
    map_le_iff_le_comap.symm
  simp_rw [eq]
  rw [annihilator_law e f hu (fun U => Y ≤ U)]
  exact hit_bound f (Nat.sub_le m u) Y rank

end Persistence.FirstLoss
