import Persistence.PaymentThreshold
import Persistence.ColumnEvents

/-! CCXXX §7. The actual residual space is the common kernel in
coordinates. A competing failure forces a concentrated set of columns.
A zero column or zero column sum gives a simplex failure. -/
noncomputable section
namespace Persistence.Payment
open Module Submodule Adaptation FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple)
open scoped TensorProduct
variable {k p m h : ℕ} [Fact p.Prime] {w : List ℕ}

private theorem pullback {E : Type} [NormedAddCommGroup E] {S : Submodule ℤ E}
    (b : Basis (Fin k) ℤ S) (F : AdaptiveFlags.Flag (Fin p) k) (v : Fin k → Fin h → ZMod p)
    (ker : residualSpace (LinearEquiv.refl (ZMod p) (Fin k → ZMod p)) F h =
      LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v)) :
    ∃ H : (ZMod p ⊗[ℤ] S) →ₗ[ZMod p] (Fin h → ZMod p),
      H.ker = residualSpace (b.baseChange (ZMod p)).equivFun F h ∧
      ∀ i, H (reduce p (b i)) = v i := by
  let e := (b.baseChange (ZMod p)).equivFun
  let f := (Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v
  refine ⟨f.comp e.toLinearMap,?_,?_⟩
  · rw [LinearMap.ker_comp]
    unfold f
    rw [← ker]
    ext x
    rw [mem_comap,residual_mem,residual_mem]
    rfl
  intro i
  have eq : e (reduce p (b i)) = Pi.basisFun (ZMod p) (Fin k) i := by
    funext j
    rw [← show b.baseChange (ZMod p) i = reduce p (b i) from b.baseChange_apply _ _]
    unfold e
    rw [Basis.equivFun_self,Pi.basisFun_apply,Pi.single_apply]
    simp [eq_comm]
  change f (e _) = _
  rw [eq,Basis.constr_basis]

variable [NeZero k]

theorem on_columns (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊)
    (word : w.reverse = Pair.deletion k h)
    (L : ChainTuple p ![1,k]) (v : Fin k → Fin h → ZMod p)
    (ker : residualSpace (LinearEquiv.refl (ZMod p) (Fin k → ZMod p)) (observe (prime p) (L 1)) h =
      LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v)) :
    (¬cube hk p w L → Compete m (needed k p) v) ∧ (Extra v → ¬simplex k p w L) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let F : AdaptiveFlags.Flag (Fin p) k := observe (prime p) (L 1)
  constructor
  · intro fail
    by_cases zero : ∃ i, v i = 0
    · exact Or.inl zero
    let b := Deformation.basis hk (le_refl (0:ℝ))
    have rk : (⊥ : Submodule ℝ (Deformation.Ambient k)) < ⊤ :=
      (Deformation.plane_cheap hk).1.trans_le le_top
    rw [cube,Pair.at_left _ _ rk L word,sub_sub_cancel,not_lt] at fail
    obtain ⟨H,he,col⟩ := pullback b F v ker
    have miss (i : Fin k) : H (reduce p (b i)) ≠ 0 :=
      fun z => zero ⟨i,(col i).symm.trans z⟩
    obtain ⟨I,Y,pos,bound,inc,pay⟩ := cube_witness hk hm eq H miss (by rw [he]; exact fail)
    refine Or.inr ⟨Y,pos,bound,pay.trans (Set.ncard_le_ncard ?_)⟩
    intro i hi
    change v i ∈ Y
    rw [← col]
    exact inc _ hi
  intro extra
  have rank : (⊥ : Submodule ℝ (Simplex.space k)) < ⊤ :=
    (bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp
      (Simplex.nonzero (Fin.last k)))).trans_le le_top
  rw [simplex,Pair.at_left _ _ rank L word,sub_sub_cancel,not_lt]
  obtain ⟨H,he,col⟩ := pullback (vertexBasis k) F v ker
  apply simplex_failure F h
  rcases extra with ⟨i,hv⟩|sum
  · left
    refine ⟨i,?_⟩
    rw [← Cubic.code_axis (vertexBasis k) i p,← residual_mem,← he,LinearMap.mem_ker,col,hv]
  right
  rw [← sum_code (k:=k) p,← residual_mem,← he,LinearMap.mem_ker,map_sum,map_sum]
  simp_rw [col]
  exact sum

end Persistence.Payment
