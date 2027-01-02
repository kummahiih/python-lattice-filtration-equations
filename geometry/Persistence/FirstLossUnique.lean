import Persistence.FirstLossRadius
import Persistence.PairIsometry

/-!
CCXXX §§9–9.2. At equality for a hyperplane the Gram matrix determines
the signs up to a common reversal. The same isometry identifies both
the full integral lattice and its exceptional plane with the wall model.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Deformation Matrix
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- An isometry matching the specified columns, without changing their order. -/
theorem gram_isometry (b : Basis (Fin k) ℝ E) (d : Basis (Fin k) ℝ F)
    (eq : gram ℝ b = gram ℝ d) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ i, e (b i) = d i := by
  let f := b.equiv d (Equiv.refl _)
  have col (i) : f (b i) = d i := b.equiv_apply i d (Equiv.refl _)
  have dot_eq (i j) : ⟪f (b i),f (b j)⟫ = ⟪b i,b j⟫ := by
    rw [col,col]
    exact congrArg (fun G => G i j) eq.symm
  have length (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← b.sum_repr x,map_sum]
    simp only [map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,dot_eq]
  exact ⟨{f with norm_map' := length},col⟩

/-- Each column has a nonzero inner product with a fixed reference
column. This forces the relative signs, including in rank two. -/
theorem wall_signs {w : Fin k → E} {s t : Fin k → ℝ} (hk : 1 < k)
    (hs : ∀ i, |s i| = 1) (ht : ∀ i, |t i| = 1)
    (gs : gram ℝ (fun i => s i • w i) = scale k (wall k) • model (Fin k) (wall k))
    (gt : gram ℝ (fun i => t i • w i) = scale k (wall k) • model (Fin k) (wall k)) :
    ∃ r : ℝ, |r| = 1 ∧ ∀ i, s i = r * t i := by
  let j : Fin k := ⟨0,by omega⟩
  refine ⟨s j * t j,by rw [abs_mul,hs,ht,one_mul],fun i => ?_⟩
  have pos := wall_pos hk
  have entry : 0 < (scale k (wall k) • model (Fin k) (wall k)) i j := by
    rw [← gram_eq pos.le,gram_apply,Deformation.dot pos.le]
    have := scale_pos (k := k) pos.le
    split <;> positivity
  have a := congrArg (fun G => G i j) gs
  have b := congrArg (fun G => G i j) gt
  simp only [gram_apply,real_inner_smul_left,real_inner_smul_right,← mul_assoc] at a b
  have ne : ⟪w i,w j⟫ ≠ 0 := by
    intro z
    rw [← a,z,mul_zero] at entry
    exact lt_irrefl _ entry
  have eq : s j * s i = t j * t i := mul_right_cancel₀ ne (a.trans b.symm)
  have one : s j ^ 2 = 1 := by rw [← sq_abs,hs,one_pow]
  calc
    s i = s j * s i * s j := by rw [mul_comm (s j),mul_assoc,← sq,one,mul_one]
    _ = s j * t j * t i := by rw [eq]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U W : Submodule ℝ E}
    {n : ℕ} {v : Fin k → M}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem oriented_basis {w : Fin k → E} (hk : 1 < k) (rank : finrank ℝ E = k)
    (gs : gram ℝ w = scale k (wall k) • model (Fin k) (wall k)) :
    ∃ b : Basis (Fin k) ℝ E, ⇑b = w := by
  have li : LinearIndependent ℝ w := linearIndependent_of_det_gram_ne_zero (by
    rw [gs,← gram_eq (wall_pos hk).le,det_one hk (wall_pos hk).le]
    exact one_ne_zero)
  have top : span ℝ (Set.range w) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_span_eq_card li,Fintype.card_fin,rank])
  exact ⟨Basis.mk li top.ge,Basis.coe_mk _ _⟩

/-- For a fixed short list there is only one possible exceptional
hyperplane at the wall. Both codimension conditions are explicit. -/
theorem unique_plane (c : Config n v U (threshold n)) (d : Config n v W (threshold n))
    (eq : k = n) (hu : finrank ℝ U + 1 = k) (hw : finrank ℝ W + 1 = k) : U = W := by
  subst n
  obtain ⟨_,_,s,hs,gs,pu⟩ := (c.hyperplane hu).2 rfl
  obtain ⟨_,_,t,ht,gt,pw⟩ := (d.hyperplane hw).2 rfl
  rw [Fintype.card_fin] at gs gt
  obtain ⟨r,hr,sign⟩ := wall_signs c.lower hs ht gs gt
  have nz : r ≠ 0 := abs_ne_zero.mp (hr.symm ▸ one_ne_zero)
  obtain ⟨b,hb⟩ := oriented_basis c.lower c.rank gs
  ext x
  have expand := b.sum_repr x
  rw [hb] at expand
  have same : ∑ i, b.repr x i • (s i • (v i : E)) =
      r • ∑ i, b.repr x i • (t i • (v i : E)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [sign,mul_smul,smul_comm (b.repr x i) r]
  rw [← expand,pu,same,W.smul_mem_iff nz,pw]

/-- At the hyperplane endpoint, a single isometry identifies the
lattice, oriented frame and exceptional section. -/
theorem model_isometry (c : Config n v U (threshold n)) (eq : k = n)
    (hu : finrank ℝ U + 1 = k) :
    ∃ (e : Ambient k ≃ₗᵢ[ℝ] E) (s : Fin k → ℝ),
      (∀ i, |s i| = 1) ∧ (∀ i, e (Deformation.v (wall k) i) = s i • (v i : E)) ∧
      Pair.Maps e (lattice k (wall k)) M ∧ (∀ x, x ∈ plane k (wall k) ↔ e x ∈ U) := by
  subst n
  obtain ⟨_,⟨b,hb⟩,s,hs,gs,pu⟩ := (c.hyperplane hu).2 rfl
  have ht := (wall_pos c.lower).le
  rw [Fintype.card_fin] at gs
  obtain ⟨d,hd⟩ := oriented_basis c.lower c.rank gs
  let a := Basis.mk (independent c.lower ht) (spans c.lower ht).ge
  have geq : gram ℝ a = gram ℝ d := by rw [Basis.coe_mk,hd,gs,gram_eq ht]
  obtain ⟨e,col⟩ := gram_isometry a d geq
  rw [Basis.coe_mk,hd] at col
  refine ⟨e,s,hs,col,?_,?_⟩
  · let P := sect M (span ℝ (Set.range fun i => (v i : E)))
    have eq : P = M := by
      have all : span ℝ (Set.range fun i => (v i : E)) = ⊤ :=
        eq_top_of_finrank_eq (by rw [finrank_span_eq_card c.independent,Fintype.card_fin,c.rank])
      simp [P,sect,all]
    have generate : span ℤ (Set.range fun i => (v i : E)) = M := by
      have vec : P.subtype ∘ b = (fun i => (v i : E)) := funext hb
      rw [← vec,Set.range_comp,← map_span,b.span_eq,Submodule.map_top,range_subtype,eq]
    have member (L : Submodule ℤ E) (i) : s i • (v i : E) ∈ L ↔ (v i : E) ∈ L := by
      rcases (abs_eq zero_le_one).mp (hs i) with h|h <;> simp [h]
    have image : Pair.image e (lattice k (wall k)) = M := by
      have vec : (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) ∘
          (@Deformation.v k (wall k)) = (fun i => s i • (v i : E)) := funext col
      rw [Pair.image,lattice,map_span,← Set.range_comp,vec]
      apply le_antisymm
      · exact span_le.mpr (Set.range_subset_iff.mpr fun i => (member M i).mpr (v i).property)
      conv_lhs => rw [← generate]
      exact span_le.mpr (Set.range_subset_iff.mpr fun i =>
        (member _ i).mp (subset_span (Set.mem_range_self i)))
    exact image ▸ Pair.maps_image e _
  intro x
  have expand := a.sum_repr x
  rw [Basis.coe_mk] at expand
  rw [← expand,plane_iff ht,map_sum]
  simp only [map_smul,col,pu]

end Persistence.FirstLoss
