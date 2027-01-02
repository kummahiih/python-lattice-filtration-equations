import Persistence.TransferFlags

/-!
CCXXX §7. The full-rank column tuples with prescribed kernel are
parametrized without multiplicity by the automorphisms of the target.
-/
noncomputable section
namespace Persistence.Payment
open LatticeFiltration PrimeFlags Module Submodule

variable {p k h : ℕ} [Fact p.Prime]

private theorem count_parametrization {X Y : Type} [Finite X] (P : Y → Prop)
    (f : X → Y) (inj : Function.Injective f) (all : ∀ y, (∃ x, f x = y) ↔ P y) :
    Count P (Nat.card X) := by
  let _ := Fintype.ofFinite X
  refine ⟨Finset.univ.toList.map f,Finset.nodup_toList _ |>.map inj,?_,?_⟩
  · intro y
    rw [← all]
    simp
  simp [Nat.card_eq_fintype_card]

private theorem finite_aut (p h : ℕ) [Fact p.Prime] :
    Finite ((Fin h → ZMod p) ≃ₗ[ZMod p] (Fin h → ZMod p)) :=
  Finite.of_injective (fun a => ⇑a) DFunLike.coe_injective

theorem aut_positive (p h : ℕ) [Fact p.Prime] :
    0 < Nat.card ((Fin h → ZMod p) ≃ₗ[ZMod p] (Fin h → ZMod p)) := by
  let _ := finite_aut p h
  exact Nat.card_pos

theorem kernel_rank (v : Fin k → Fin h → ZMod p)
    (full : span (ZMod p) (Set.range v) = ⊤) :
    finrank (ZMod p) (LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v)) =
      k - h := by
  have eq := LinearMap.finrank_range_add_finrank_ker
    ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v)
  rw [Basis.constr_range,full,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,
    Fintype.card_fin] at eq
  omega

/-- All full-rank matrices with kernel U, including matrices with zero columns. -/
theorem column_count (le : h ≤ k) (U : Submodule (ZMod p) (Fin k → ZMod p))
    (hU : finrank (ZMod p) U = k - h) :
    Count (fun v : Fin k → Fin h → ZMod p => span (ZMod p) (Set.range v) = ⊤ ∧
      U = LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v))
      (Nat.card ((Fin h → ZMod p) ≃ₗ[ZMod p] (Fin h → ZMod p))) := by
  let _ := finite_aut p h
  let e : ((Fin k → ZMod p) ⧸ U) ≃ₗ[ZMod p] (Fin h → ZMod p) :=
    LinearEquiv.ofFinrankEq _ _ (by
      have eq := U.finrank_quotient_add_finrank
      rw [hU,finrank_pi,Fintype.card_fin] at eq
      rw [finrank_pi,Fintype.card_fin]
      omega)
  let F := (Pi.basisFun (ZMod p) (Fin k)).constr (M':=Fin h → ZMod p) (ZMod p)
  let f (a : (Fin h → ZMod p) ≃ₗ[ZMod p] (Fin h → ZMod p)) :=
    F.symm ((e.trans a).toLinearMap.comp U.mkQ)
  apply count_parametrization _ f
  · intro a b eq
    have same := F.symm.injective eq
    apply LinearEquiv.ext
    intro w
    obtain ⟨x,rfl⟩ := e.surjective w
    obtain ⟨y,rfl⟩ := U.mkQ_surjective x
    exact DFunLike.congr_fun same y
  intro v
  rw [← Basis.constr_range (Pi.basisFun (ZMod p) (Fin k)) (ZMod p),LinearMap.range_eq_top]
  change (∃ a, f a = v) ↔ Function.Surjective (F v) ∧ U = LinearMap.ker (F v)
  constructor
  · rintro ⟨a,rfl⟩
    rw [show F (f a) = _ from F.apply_symm_apply ((e.trans a).toLinearMap.comp U.mkQ)]
    refine ⟨(e.trans a).surjective.comp U.mkQ_surjective,?_⟩
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (e.trans a).ker,ker_mkQ]
  rintro ⟨full,eq⟩
  subst U
  refine ⟨e.symm.trans ((F v).quotKerEquivOfSurjective full),?_⟩
  apply F.injective
  unfold f
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change (F v).quotKerEquivOfSurjective full (e.symm (e _)) = F v x
  rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

end Persistence.Payment
