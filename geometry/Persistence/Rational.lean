import Persistence.Saturation
import Persistence.Finiteness

/-!
CCXXX §5. A rational section in the metric model determines a genuine
subspace of ℚ ⊗ M. Passing to these subspaces preserves and reflects
all finite distributive tests, even when integral sums have nontrivial
index in their saturation.
-/

noncomputable section
namespace Persistence.Adaptation
open Module Submodule MeasureTheory
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V : Submodule ℝ E}

def rationalize (M : Submodule ℤ E) (U : Submodule ℝ E) :
    Submodule ℚ (ℚ ⊗[ℤ] M) := (inside M U).baseChange ℚ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] in
theorem rationalize_mono (uv : U ≤ V) : rationalize M U ≤ rationalize M V :=
  baseChange_mono _ (show inside M U ≤ inside M V from
    fun x hx => uv (show (x : E) ∈ U from hx))

/-- The integral section is a direct summand, so its scalar extension
embeds. Its integral rank is its real dimension by rationality. -/
theorem rationalize_rank (hu : Full M U) : finrank ℚ (rationalize M U) = finrank ℝ U := by
  obtain ⟨K,hK⟩ := complement (inside_saturated M U)
  have eq : ((inside M U).projectionOnto K hK).baseChange ℚ ∘ₗ
      (inside M U).subtype.baseChange ℚ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,projectionOnto_comp_subtype,LinearMap.baseChange_id]
  have inj : Function.Injective ((inside M U).subtype.baseChange ℚ) :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun eq x)
  have e : (inside M U).map M.subtype = sect M U := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  unfold rationalize baseChange
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_baseChange,
    ((inside M U).equivMapOfInjective M.subtype M.subtype_injective).finrank_eq,e,hu.rank]

local instance rationalSectionMeasure (S : Submodule ℝ E) : MeasureSpace S := measureSpaceOfInnerProductSpace

/-- Clear the index of the generated lattice in the saturated join. -/
theorem multiple_in_sum (hu : Full M U) (hv : Full M V) (x : M)
    (hx : x ∈ inside M (U ⊔ V)) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ inside M U ⊔ inside M V := by
  let N := generated M U V
  have hn : N ≤ M := sup_le inf_le_left inf_le_left
  have : DiscreteTopology N := discrete_sub hn
  have a : Full N (U ⊔ V) := (generated_bound hu hv).1
  have b := hu.sup hv
  have := a.lattice
  have := b.lattice
  have le : slice N (U ⊔ V) ≤ slice M (U ⊔ V) := fun _ h => hn h
  let k := (slice N (U ⊔ V)).toAddSubgroup.relIndex (slice M (U ⊔ V)).toAddSubgroup
  have pk : 0 < (k : ℝ) := by
    unfold k
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
    exact div_pos a.vol_pos b.vol_pos
  have nz : 0 < k := by exact_mod_cast pk
  obtain ⟨n,pos,_,mem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero nz.ne'
    (show (⟨x,hx⟩ : ↥(U ⊔ V)) ∈ (slice M (U ⊔ V)).toAddSubgroup from x.2)
  have nx : n • (x : E) ∈ N := mem.1
  obtain ⟨u,hu',v,hv',sum⟩ := mem_sup.mp nx
  exact ⟨n,pos,mem_sup.mpr ⟨⟨u,hu'.1⟩,hu'.2,⟨v,hv'.1⟩,hv'.2,Subtype.ext sum⟩⟩

theorem rationalize_sup (hu : Full M U) (hv : Full M V) :
    rationalize M (U ⊔ V) = rationalize M U ⊔ rationalize M V := by
  refine le_antisymm ?_ (sup_le (rationalize_mono le_sup_left) (rationalize_mono le_sup_right))
  rw [rationalize, baseChange_eq_span, span_le]
  rintro _ ⟨x,hx,rfl⟩
  let f := TensorProduct.mk ℤ ℚ M 1
  let S := rationalize M U ⊔ rationalize M V
  obtain ⟨n,hn,mem⟩ := multiple_in_sum hu hv x hx
  obtain ⟨u,hu',v,hv',sum⟩ := mem_sup.mp mem
  have a : f u ∈ rationalize M U := tmul_mem_baseChange_of_mem 1 hu'
  have b : f v ∈ rationalize M V := tmul_mem_baseChange_of_mem 1 hv'
  have h : (n : ℚ) • f x ∈ S := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← sum, map_add]
    exact mem_sup.mpr ⟨_,a,_,b,rfl⟩
  change f x ∈ S
  simpa only [inv_smul_smul₀ (show (n : ℚ) ≠ 0 by positivity)] using S.smul_mem (n : ℚ)⁻¹ h

theorem rationalize_inf (hu : Full M U) (hv : Full M V) :
    rationalize M (U ⊓ V) = rationalize M U ⊓ rationalize M V := by
  apply eq_of_le_of_finrank_eq (le_inf (rationalize_mono inf_le_left) (rationalize_mono inf_le_right))
  have eq := (rationalize M U).finrank_sup_add_finrank_inf_eq (rationalize M V)
  rw [← rationalize_sup hu hv,rationalize_rank (hu.sup hv),rationalize_rank hu,rationalize_rank hv] at eq
  rw [rationalize_rank (hu.inf hv)]
  exact Nat.add_left_cancel ((U.finrank_sup_add_finrank_inf_eq V).trans eq.symm)

theorem rationalize_eq_iff (hu : Full M U) (hv : Full M V) :
    rationalize M U = rationalize M V ↔ U = V := by
  refine ⟨fun eq => ?_, fun e => congrArg _ e⟩
  have rk := rationalize_rank (hu.inf hv)
  rw [rationalize_inf hu hv,eq,inf_idem,rationalize_rank hv] at rk
  have same := congrArg (fun S : Submodule ℚ (ℚ ⊗[ℤ] M) => finrank ℚ S) eq
  rw [rationalize_rank hu,rationalize_rank hv] at same
  exact (eq_of_le_of_finrank_eq inf_le_left (rk.symm.trans same.symm)).symm.trans
    (eq_of_le_of_finrank_eq inf_le_right rk.symm)

variable {ι : Type} [Finite ι] {F : ι → Submodule ℝ E}

theorem rationalize_join (full : ∀ i, Full M (F i)) (J : Set ι) :
    Full M (join F J) ∧ rationalize M (join F J) = join (fun i => rationalize M (F i)) J := by
  induction J, J.toFinite using Set.Finite.induction_on with
  | empty =>
    have zero : inside M ⊥ = ⊥ := by ext; simp [inside]
    simp [join,full_bot,rationalize,zero]
  | @insert i J _ _ ih =>
    rw [show join F (insert i J) = F i ⊔ join F J by simp only [join,iSup_insert]]
    refine ⟨(full i).sup ih.1, ?_⟩
    rw [rationalize_sup (full i) ih.1,ih.2]
    simp only [join,iSup_insert]

variable [IsZLattice ℝ M]

theorem rationalize_meet (full : ∀ i, Full M (F i)) (C : Set ι) :
    Full M (meet F C) ∧ rationalize M (meet F C) = meet (fun i => rationalize M (F i)) C := by
  induction C, C.toFinite using Set.Finite.induction_on with
  | empty =>
    have top : inside M ⊤ = ⊤ := by ext; simp [inside]
    simp [meet,full_top,rationalize,top]
  | @insert i C _ _ ih =>
    rw [meet_insert,meet_insert,rationalize_inf ih.1 (full i),ih.2]
    exact ⟨ih.1.inf (full i),rfl⟩

theorem rationalize_distribution (full : ∀ i, Full M (F i)) (C J : Set ι) :
    let G := fun i => rationalize M (F i)
    meet F C ⊓ join F J = join (fun i => meet F C ⊓ F i) J ↔
      meet G C ⊓ join G J = join (fun i => meet G C ⊓ G i) J := by
  intro G
  obtain ⟨hc,ec⟩ := rationalize_meet full C
  obtain ⟨hj,ej⟩ := rationalize_join full J
  obtain ⟨hd,ed⟩ := rationalize_join (fun i => hc.inf (full i)) J
  rw [← rationalize_eq_iff (hc.inf hj) hd, rationalize_inf hc hj, ed]
  simp_rw [fun i => rationalize_inf hc (full i),ec,ej]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- CCXXX §5. Rational simultaneous adaptation means a single basis of
the rational lattice space, equivalently a real adapted basis for the
same rational sections. No saturation of integral joins is assumed. -/
theorem rational_adapted (full : ∀ i, Full M (F i)) :
    Adapted F ↔ Adapted (fun i => (inside M (F i)).baseChange ℚ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  rw [field_iff,field_iff]
  exact forall_congr' fun C => forall_congr' fun J =>
    imp_congr_right fun _ => rationalize_distribution full C J

end Persistence.Adaptation
