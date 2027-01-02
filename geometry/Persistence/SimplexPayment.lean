import Persistence.SimplexPaymentIndex
import Persistence.DeformationSections
import Persistence.Cubic

/-!
CCXXX §7. A cubic failure with no surviving coordinate line must pay
a nonzero index. The rank of the actual image controls the number of
columns concentrated in a common subspace.
-/
noncomputable section
namespace Persistence.Payment
open Module Submodule Adaptation Deformation
open scoped TensorProduct RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {k r : ℕ}

theorem split_axes (b : Basis (Fin k) ℤ M) (ho : Orthonormal ℝ (fun i => (b i : E)))
    (hu : Full M U) :
    ∃ (I : Set (Fin k)) (Y : Submodule ℝ E), (∀ i, i ∈ I ↔ (b i : E) ∈ U) ∧
      Full M Y ∧ (∀ i, (b i : E) ∉ Y) ∧ finrank ℝ U = I.ncard + finrank ℝ Y ∧
      cost M Y ≤ cost M U := by
  classical
  let I := {i | (b i : E) ∈ U}
  let w := fun i => (b i : E)
  let X := Adaptation.join (fun i => ℝ ∙ w i) I
  have axes (i : Fin k) (hi : i ∈ I) : w i ∈ X :=
    (le_iSup₂_of_le i hi le_rfl : ℝ ∙ w i ≤ X) (mem_span_singleton_self _)
  have incl : X ≤ U := iSup₂_le fun _ h => (span_singleton_le_iff_mem _ _).mpr h
  have rank : finrank ℝ X = I.ncard := by
    have e : X = span ℝ (Set.range (w ∘ (Subtype.val : I → Fin k))) := by
      apply le_antisymm (iSup₂_le ?_) (span_le.mpr ?_)
      · intro i hi
        exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨⟨i,hi⟩,rfl⟩)
      rintro _ ⟨i,rfl⟩
      exact axes _ i.property
    rw [e,finrank_span_eq_card (ho.linearIndependent.comp _ Subtype.val_injective),
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have norm := Cubic.normalized ho
  obtain ⟨hx,cx,_⟩ := join_bound norm (fun i => (Cubic.line ho i).1)
    (fun i => (Cubic.line ho i).2.le) le_rfl I (by simp)
  have hc : Full M Xᗮ := by
    rw [← Cubic.dual_eq ho]
    exact hx.dual
  have costX := normalized_dual_cost norm hx
  rw [Cubic.dual_eq ho] at costX
  have costC : cost M Xᗮ ≤ 0 := by
    rw [mul_zero] at cx
    exact costX.le.trans cx
  have top : U ⊔ Xᗮ = ⊤ := eq_top_iff.mpr (by
    rw [← sup_orthogonal_of_hasOrthogonalProjection (K := X)]
    exact sup_le_sup_right incl _)
  refine ⟨I,U ⊓ Xᗮ,fun _ => Iff.rfl,hu.inf hc,?_,?_,?_⟩
  · intro i hi
    have z := (mem_orthogonal' X _).mp hi.2 (w i) (axes i hi.1)
    exact ho.ne_zero i (inner_self_eq_zero.mp z)
  · have eq := U.finrank_sup_add_finrank_inf_eq Xᗮ
    rw [top,finrank_top,← X.finrank_add_finrank_orthogonal,rank] at eq
    omega
  have bound := submodular hu hc
  rw [top,norm.unit] at bound
  linarith

theorem circuit_cutoff (hk : 1 < k) (hr : 0 < r) (hrk : r ≤ k) :
    2 * r * circuitConstant k < Real.logb 2 ((r:ℝ)+1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h : 2 * k * circuitConstant k < Real.logb 2 ((k:ℝ)+1) := by
    rw [circuitConstant,mul_div_cancel₀ _ (by positivity)]
    apply Real.logb_lt_logb (by norm_num) (by positivity)
    rw [div_lt_iff₀ (by positivity),← pow_succ',Nat.sub_add_cancel (by omega)]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  rcases hrk.eq_or_lt with he|hl
  · subst r
    exact h
  have e := power_compare hr hl (by norm_num : (0:ℝ) < 1)
  rw [mul_one,mul_one] at e
  have bound := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) e
  rw [Real.logb_pow,Real.logb_pow,add_comm 1 (r:ℝ),add_comm 1 (k:ℝ)] at bound
  apply lt_of_mul_lt_mul_left _ hk'.le
  linarith only [mul_lt_mul_of_pos_left h hr',bound]

theorem remainder (hk : 1 < k) (b : Basis (Fin k) ℤ M) (ho : Orthonormal ℝ (fun i => (b i : E)))
    (hu : Full M U) (no : ∀ i, (b i : E) ∉ U) :
    circuitConstant k * dim U ≤ cost M U ∧
    (⊥ < U → circuitConstant k * dim U < cost M U) := by
  by_cases z : U = ⊥
  · subst U
    simp [dim,cost_bot]
  have pos := finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr z)
  rw [finrank_bot] at pos
  have rank := U.finrank_le
  rw [finrank_eq_card_basis (b.ofZLatticeBasis ℝ M),Fintype.card_fin] at rank
  have sp : span ℤ (Set.range fun i => (b i : E)) = M := by
    have e : (fun i => (b i : E)) = b.ofZLatticeBasis ℝ M :=
      funext fun i => (b.ofZLatticeBasis_apply ℝ M i).symm
    rw [e,b.ofZLatticeBasis_span ℝ M]
  have lower := cube_section sp ho hu no
  have h := (circuit_cutoff hk pos rank).trans_le
    ((Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity)
      (pow_pos hu.vol_pos 2)).mpr lower)
  rw [Real.logb_pow,Nat.cast_ofNat] at h
  have gap : circuitConstant k * dim U < cost M U := by
    unfold cost dim
    linarith
  exact ⟨gap.le,fun _ => gap⟩

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]

/-- A noncoordinate failure at the simplex allowance forces concentration
of the columns of the defining map. The exceptional set is precisely the
axes in an attaining section, and the space is its actual image. -/
theorem concentration (hk : 1 < k) (b : Basis (Fin k) ℤ M)
    (ho : Orthonormal ℝ (fun i => (b i : E)))
    (H : (ZMod p ⊗[ℤ] M) →ₗ[ZMod p] V) (no : ∀ i, H (reduce p (b i)) ≠ 0)
    (hit : outgoing (preimageGrade H.ker) ⊥ ≤ circuitConstant k) :
    ∃ (I : Set (Fin k)) (Y : Submodule (ZMod p) V),
      I.Nonempty ∧ 0 < finrank (ZMod p) Y ∧
      (∀ i ∈ I, H (reduce p (b i)) ∈ Y) ∧
      finrank (ZMod p) Y * Real.logb 2 p ≤ I.ncard * circuitConstant k := by
  have hp := (Fact.out : p.Prime)
  have d := preimage_between hp H.ker
  have := discrete_sub d.upper
  have := d.lattice
  have rank : (⊥ : Submodule ℝ E) < ⊤ := by
    let i : Fin k := ⟨0,by omega⟩
    exact (bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp (ho.ne_zero i))).trans_le le_top
  obtain ⟨U,hu,nz,att,_⟩ := outgoing_attained (M := preimageGrade H.ker) rank
  have h := att.le.trans hit
  rw [slope,div_le_iff₀ (sub_pos.mpr (dim_strict nz)),cost_bot,
    show dim (⊥ : Submodule ℝ E) = 0 by simp [dim],sub_zero,sub_zero] at h
  have old := d.full.mpr hu
  rw [image_cost H old] at h
  obtain ⟨I,X,mem,full,miss,size,price⟩ := split_axes b ho old
  have dim_eq : dim U = I.ncard + dim X := by simp [dim,size]
  let Y := image H U
  have eq : cost M U + finrank (ZMod p) Y * Real.logb 2 p ≤
      circuitConstant k * (I.ncard + dim X) := by rwa [← dim_eq]
  have rem := remainder hk b ho full miss
  have pt : 0 < Real.logb 2 p := Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)
  have nonempty : I.Nonempty := by
    by_contra z
    have card : I.ncard = 0 := by simp [Set.not_nonempty_iff_eq_empty.mp z]
    have pos := finrank_lt_finrank_of_lt nz
    rw [finrank_bot,size,card,zero_add] at pos
    have ne : ⊥ < X := bot_lt_iff_ne_bot.mpr (mt Submodule.finrank_eq_zero.mpr pos.ne')
    rw [card,Nat.cast_zero,zero_add] at eq
    linarith only [eq,price,rem.2 ne,
      (show 0 ≤ (finrank (ZMod p) Y:ℝ) * Real.logb 2 p by positivity)]
  have belongs (i : Fin k) (hi : i ∈ I) : H (reduce p (b i)) ∈ Y :=
    ⟨reduce p (b i),tmul_mem_baseChange_of_mem 1
      (show b i ∈ inside M U from (mem i).mp hi),rfl⟩
  refine ⟨I,Y,nonempty,?_,belongs,?_⟩
  · obtain ⟨i,hi⟩ := nonempty
    have ne : Y ≠ ⊥ := by
      intro z
      have mem := belongs i hi
      rw [z,mem_bot] at mem
      exact no i mem
    simpa using finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr ne)
  linarith only [eq,price,rem.1]

/-- The counting form of the concentration obstruction. In particular
the nonzero-column event is impossible if the integer part of D is zero. -/
theorem column_threshold (hk : 1 < k) (b : Basis (Fin k) ℤ M)
    (ho : Orthonormal ℝ (fun i => (b i : E)))
    (H : (ZMod p ⊗[ℤ] M) →ₗ[ZMod p] V) (no : ∀ i, H (reduce p (b i)) ≠ 0)
    (hit : outgoing (preimageGrade H.ker) ⊥ ≤ circuitConstant k) :
    let D := (k:ℝ) * circuitConstant k / Real.logb 2 p
    ∃ (Y : Submodule (ZMod p) V), 1 ≤ finrank (ZMod p) Y ∧
      finrank (ZMod p) Y ≤ ⌊D⌋₊ ∧
      (finrank (ZMod p) Y:ℝ) * k / D ≤
        ({i | H (reduce p (b i)) ∈ Y}.ncard : ℝ) := by
  obtain ⟨I,Y,_,pos,belongs,bound⟩ := concentration hk b ho H no hit
  let T := Real.logb 2 p
  let D := (k:ℝ) * circuitConstant k / T
  have ht : 0 < T := Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have size : (I.ncard:ℝ) ≤ k := by
    exact_mod_cast (show I.ncard ≤ k by
      simpa using Set.ncard_le_ncard (Set.subset_univ I))
  have py : (0:ℝ) < finrank (ZMod p) Y := by exact_mod_cast pos
  have pc := pos_of_mul_pos_right ((mul_pos py ht).trans_le bound) (by positivity)
  have low : (finrank (ZMod p) Y:ℝ) ≤ D :=
    (le_div_iff₀ ht).mpr (bound.trans (mul_le_mul_of_nonneg_right size pc.le))
  refine ⟨Y,pos,Nat.le_floor low,?_⟩
  have count : (I.ncard:ℝ) ≤ ({i | H (reduce p (b i)) ∈ Y}.ncard:ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (show I ⊆ {i | H (reduce p (b i)) ∈ Y} from
      fun _ hi => belongs _ hi)
  apply le_trans _ count
  apply (div_le_iff₀ (py.trans_le low)).mpr
  rw [show D = (k:ℝ) * circuitConstant k / T from rfl,← mul_div_assoc,le_div_iff₀ ht]
  change ((finrank (ZMod p) Y:ℝ) * k) * Real.logb 2 p ≤ _
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) k)]

end Persistence.Payment
