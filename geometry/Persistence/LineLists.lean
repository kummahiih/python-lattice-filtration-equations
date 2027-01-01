import Persistence.ShortReduction
import Persistence.CubicModel

/-!
The entire two lists in CCXXX Lemma 3.2, indexed by rational lines.
Their reductions use the saturated sections. The two signs of a
primitive representative give the same line.
-/
noncomputable section
namespace Persistence.ShortLines
open Module Submodule Adaptation Cubic
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {δ : ℝ}

theorem finite_lines (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] (δ : ℝ) :
    (shortLines M δ).Finite := by
  refine (finite_sections (M := M) (2 ^ δ)).subset ?_
  intro U hu
  refine ⟨hu.1, ?_⟩
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hu.1.vol_pos (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact hu.2.2

/-- Choose one primitive representative on each line. Its log length
is the cost of the section, yielding the prescribed norm bound. -/
theorem representatives (M : Submodule ℤ E) [DiscreteTopology M] (δ : ℝ) :
    ∃ v : shortLines M δ → M, (∀ i, (v i : E) ≠ 0) ∧
      (∀ i, ℝ ∙ (v i : E) = i.val) ∧ (∀ i, inside M i.val = ℤ ∙ v i) ∧
      (∀ i, ‖(v i : E)‖ ≤ 2 ^ δ) ∧ (∀ i j, i ≠ j → ℝ ∙ (v i : E) ≠ ℝ ∙ (v j : E)) := by
  have one (i : shortLines M δ) : ∃ x, Generates M ⊥ i.val x :=
    generator full_bot i.property.1 bot_le (by rw [finrank_bot,zero_add,i.property.2.1])
  choose x hx using one
  let v : shortLines M δ → M := fun i => ⟨x i,(hx i).1.1⟩
  have nz (i) : (v i : E) ≠ 0 := (hx i).2.1
  have sp (i) : ℝ ∙ (v i : E) = i.val := eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr (hx i).1.2)
    ((finrank_span_singleton (nz i)).trans i.property.2.1.symm)
  have bottom (z : E) : proj ⊥ z = z := by rw [proj_apply]; simp
  refine ⟨v,nz,sp,?_,?_,?_⟩
  · intro i
    refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr (hx i).1.2)
    intro y hy
    obtain ⟨n,e⟩ := (hx i).2.2 _ ⟨y.2,hy⟩
    rw [bottom,bottom] at e
    exact mem_span_singleton.mpr ⟨n,Subtype.ext e.symm⟩
  · intro i
    have e := (hx i).increment full_bot i.property.1 bot_le
    rw [cost_bot,sub_zero,bottom] at e
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (norm_pos_iff.mpr (nz i)) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num)]
    exact e.ge.trans i.property.2.2
  · intro i j ne eq
    rw [sp,sp] at eq
    exact ne (Subtype.ext eq)

/-- The number of short lines is bounded by the rank before any
prime is chosen. -/
theorem line_count [IsZLattice ℝ M] (h : Normalized M)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j) :
    (shortLines M δ).ncard ≤ finrank ℝ E := by
  classical
  let : Fintype (shortLines M δ) := (finite_lines M δ).fintype
  obtain ⟨v,nz,_,_,le,diff⟩ := representatives M δ
  rw [← Set.fintypeCard_eq_ncard]
  exact (independent h small nz diff le).fintype_card_le_finrank

variable {p : ℕ} [Fact p.Prime] [IsZLattice ℝ M]
/-- The reductions of distinct short rational lines stay distinct. -/
theorem reduction_injective (h : Normalized M) (pos : 0 ≤ δ)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    Function.Injective (fun i : shortLines M δ => (inside M i.val).baseChange (ZMod p)) := by
  classical
  let : Fintype (shortLines M δ) := (finite_lines M δ).fintype
  obtain ⟨v,nz,_,eq,le,diff⟩ := representatives M δ
  have li := independent_mod h (Fact.out : p.Prime) pos cut (independent h small nz diff le) le
  intro i j same
  by_contra ne
  have out := li.notMem_span_image (show i ∉ ({j} : Set (shortLines M δ)) from ne)
  rw [Set.image_singleton] at out
  apply out
  change (inside M i.val).baseChange (ZMod p) = (inside M j.val).baseChange (ZMod p) at same
  rw [eq,eq,baseChange_span,baseChange_span,Set.image_singleton,Set.image_singleton] at same
  change ZMod p ∙ reduce p (v i) = ZMod p ∙ reduce p (v j) at same
  rw [← same]
  exact mem_span_singleton_self _

omit [DiscreteTopology M] [IsZLattice ℝ M] in
private theorem unique_small (low : ¬2 ≤ finrank ℝ E) (i j : shortLines M δ) : i = j := by
  have one (k : shortLines M δ) : k.val = ⊤ := by
    have d := k.property.2.1
    have := k.val.finrank_le
    exact eq_top_of_finrank_eq (by omega)
  exact Subtype.ext ((one i).trans (one j).symm)

/-- One coordinate basis works for every primal short line and its
dual basis works for every dual short line. Each indexing map is
injective, so the reductions count all original directions. -/
theorem line_coordinates (h : Normalized M) (pos : 0 ≤ δ)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    ∃ (b : Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M))
      (f : shortLines M δ ↪ Fin (finrank ℝ E)) (g : shortLines (dual M) δ ↪ Fin (finrank ℝ E)),
      (∀ i, (inside M i.val).baseChange (ZMod p) = ZMod p ∙ b (f i)) ∧
      (∀ j, ((inside (dual M) j.val).baseChange (ZMod p)).map
        (perfectPair M p).toLinearMap = ZMod p ∙ b.dualBasis (g j)) := by
  classical
  let : Fintype (shortLines M δ) := (finite_lines M δ).fintype
  let : Fintype (shortLines (dual M) δ) := (finite_lines (dual M) δ).fintype
  obtain ⟨v,nz,_,iv,le,dv⟩ := representatives M δ
  obtain ⟨w,nd,_,iw,ld,dw⟩ := representatives (dual M) δ
  have common : ∃ b : Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M),
      (∀ i, ∃ t, ZMod p ∙ reduce p (v i) = ZMod p ∙ b t) ∧
      (∀ j, ∃ t, perfectPair M p (reduce p (w j)) = b.dualBasis t) := by
    by_cases rank : 2 ≤ finrank ℝ E
    · exact short_compatible h rank pos small cut nz nd dv dw le ld
    exact compatible h pos cut (independent h small nz dv le)
      (independent (normalized_dual h) small nd dw ld) le ld
      (fun _ i k _ _ => unique_small rank i k) (fun _ j l _ _ => unique_small rank j l)
  obtain ⟨b,hv,hw⟩ := common
  choose f hf using hv
  choose g hg using hw
  have primal (i : shortLines M δ) :
      (inside M i.val).baseChange (ZMod p) = ZMod p ∙ b (f i) := by
    rw [iv,baseChange_span,Set.image_singleton]
    exact hf i
  have other (j : shortLines (dual M) δ) :
      ((inside (dual M) j.val).baseChange (ZMod p)).map (perfectPair M p).toLinearMap =
        ZMod p ∙ b.dualBasis (g j) := by
    rw [iw,baseChange_span,Set.image_singleton,map_span,Set.image_singleton,← hg j]
    rfl
  have fi : Function.Injective f := by
    intro i k e
    apply reduction_injective h pos small cut
    exact (primal i).trans (by rw [e]; exact (primal k).symm)
  have gi : Function.Injective g := by
    intro j l e
    apply reduction_injective (normalized_dual h) pos small cut
    apply map_injective_of_injective (f := (perfectPair M p).toLinearMap) (perfectPair M p).injective
    exact (other j).trans (by rw [e,other l])
  exact ⟨b,⟨f,fi⟩,⟨g,gi⟩,primal,other⟩

/-- The basis can be chosen at the maximum allowance of a grade.
Whenever one of its incident lists is full at a smaller allowance,
every coordinate is occupied already at that smaller allowance. -/
theorem full_line_coordinates (h : Normalized M) (pos : 0 ≤ δ)
    (small : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    ∃ b : Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M),
      (∀ ε ≤ δ, (shortLines M ε).ncard = finrank ℝ E →
        ∀ i, ∃ U ∈ shortLines M ε, (inside M U).baseChange (ZMod p) = ZMod p ∙ b i) ∧
      (∀ ε ≤ δ, (shortLines (dual M) ε).ncard = finrank ℝ E →
        ∀ j, ∃ U ∈ shortLines (dual M) ε, ((inside (dual M) U).baseChange (ZMod p)).map
          (perfectPair M p).toLinearMap = ZMod p ∙ b.dualBasis j) := by
  classical
  obtain ⟨b,f,g,hf,hg⟩ := line_coordinates h pos small cut
  have covers {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
      (e : shortLines L δ ↪ Fin (finrank ℝ E)) (ε : ℝ) (le : ε ≤ δ)
      (cnt : (shortLines L ε).ncard = finrank ℝ E) (i : Fin (finrank ℝ E)) :
      ∃ k, e k = i ∧ k.val ∈ shortLines L ε := by
    let : Fintype (shortLines L ε) := (finite_lines L ε).fintype
    let lift : shortLines L ε → shortLines L δ := fun k =>
      ⟨k.val,k.property.1,k.property.2.1,k.property.2.2.trans le⟩
    have inj : Function.Injective lift := fun _ _ he =>
      Subtype.ext (congrArg (fun k : shortLines L δ => k.val) he)
    have onto := ((Fintype.bijective_iff_injective_and_card (e ∘ lift)).mpr
      ⟨e.injective.comp inj, by rw [Set.fintypeCard_eq_ncard,cnt,Fintype.card_fin]⟩).surjective
    obtain ⟨k,hk⟩ := onto i
    exact ⟨lift k,hk,k.property⟩
  refine ⟨b,?_,?_⟩
  · intro ε le cnt i
    obtain ⟨k,rfl,hk⟩ := covers f ε le cnt i
    exact ⟨k.val,hk,hf k⟩
  · intro ε le cnt j
    obtain ⟨k,rfl,hk⟩ := covers g ε le cnt j
    exact ⟨k.val,hk,hg k⟩

end Persistence.ShortLines
