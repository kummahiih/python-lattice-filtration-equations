import Persistence.SmithBounds
import Persistence.FlagBasis

/-! A coordinate section before and after rescaling the integral generators.
The full intersection has the expected generators, even with skew lifts. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset Matrix
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : Submodule ℝ E}

theorem coordinate_volume (b : Basis ι ℝ E) (s : Finset ι)
    (hu : U = span ℝ (b '' (s : Set ι))) :
    Full (span ℤ (Set.range b)) U ∧ finrank ℝ U = s.card ∧
    vol (span ℤ (Set.range b)) U ^ 2 = (gram ℝ (fun i : s => b i)).det := by
  let M := span ℤ (Set.range b)
  let c := b.restrictScalars ℤ
  have eq : c.ofZLatticeBasis ℝ M = b := by
    ext i
    rw [Basis.ofZLatticeBasis_apply]
    exact b.restrictScalars_apply ℤ i
  have sec : sect M U = span ℤ (Set.range fun i : s => b i) := by
    have hm : (Adaptation.inside M U).map M.subtype = sect M U := by
      ext x
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
    rw [← hm,hu,← eq,Adaptation.inside_coordinate,Submodule.map_span,Set.image_image]
    have e : (fun i => M.subtype (c i)) = c.ofZLatticeBasis ℝ M :=
      funext fun i => (c.ofZLatticeBasis_apply ℝ M i).symm
    rw [e,Set.image_eq_range]
    rfl
  have sp : span ℝ (Set.range fun i : s => b i) = U := by
    rw [hu,Set.image_eq_range]
    rfl
  have full : Full M U := by rw [Full,sec,span_span_of_tower,sp]
  have li : LinearIndependent ℝ (fun i : s => b i) :=
    b.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective
  refine ⟨full,?_,?_⟩
  · rw [← sp,finrank_span_eq_card li,Fintype.card_coe]
  let a := (Basis.span (li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ sec.symm)
  rw [gram_vol full a]
  have e : (fun i => (a i : E)) = fun i : s => b i := by
    funext i
    rw [Basis.map_apply,Basis.span_apply]
    rfl
  rw [e]

theorem coordinate_cost (b : Basis ι ℝ E) (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hu : U = span ℝ (b '' (s : Set ι))) :
    cost (lattice b t) U = cost (span ℤ (Set.range b)) U + ∑ i ∈ s, Real.logb 2 (t i) := by
  let c := b.unitsSMul (fun i => Units.mk0 (t i) (ht i).ne')
  have eq (i : ι) : c i = t i • b i := Basis.unitsSMul_apply i
  have sp : U = span ℝ (c '' (s : Set ι)) := by
    rw [hu]
    apply le_antisymm
    · refine span_le.mpr ?_
      rintro _ ⟨i,hi,rfl⟩
      exact (smul_mem_iff _ (ht i).ne').mp (by
        rw [← eq]; exact subset_span ⟨i,hi,rfl⟩)
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    rw [eq]
    exact smul_mem _ _ (subset_span ⟨i,hi,rfl⟩)
  let u := fun i : s => t i
  have mat : gram ℝ (fun i : s => c i) =
      diagonal u * gram ℝ (fun i : s => b i) * diagonal u := by
    ext i j
    rw [mul_diagonal,diagonal_mul,gram_apply,gram_apply,eq,eq,real_inner_smul_left,
      real_inner_smul_right]
    dsimp [u]
    ring
  obtain ⟨f,_,a⟩ := coordinate_volume b s hu
  obtain ⟨g,_,v⟩ := coordinate_volume c s sp
  rw [mat,det_mul,det_mul,det_diagonal,← a] at v
  have hp := Finset.prod_pos (s:=univ) (f:=u) (fun i _ => ht i)
  have e : vol (span ℤ (Set.range c)) U =
      vol (span ℤ (Set.range b)) U * ∏ i, u i := by
    apply (sq_eq_sq₀ g.vol_pos.le (mul_pos f.vol_pos hp).le).mp
    rw [v]
    ring
  rw [lattice,← funext eq,cost,e,Real.logb_mul f.vol_pos.ne' hp.ne',
    Real.logb_prod _ _ (fun (i : s) _ => (show u i ≠ 0 from (ht i).ne')),cost]
  exact congrArg (_ + ·) (sum_attach s (fun i => Real.logb 2 (t i)))
end Persistence.Smith
