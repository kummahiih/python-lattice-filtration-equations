import Persistence.Duality

/-!
Cubic grades in CCXXX. An integral Gram determinant gives a half-bit
gap above cost zero. At cost zero adjoining one of the outside axes
forces its orthogonal projection to have full length.
-/
noncomputable section
namespace Persistence.Cubic
open Module Submodule Adaptation
open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {b : Basis ι ℤ M} {U : Submodule ℝ E}
    (h : Orthonormal ℝ (fun i => (b i : E)))
include h

omit h [Fintype ι] in
private theorem basis_span (b : Basis ι ℤ M) :
    span ℤ (Set.range fun i => (b i : E)) = M := by
  have e : (fun i => (b i : E)) = b.ofZLatticeBasis ℝ M :=
    funext fun i => (b.ofZLatticeBasis_apply ℝ M i).symm
  rw [e,b.ofZLatticeBasis_span ℝ M]

private theorem ortho_basis :
    ∃ o : OrthonormalBasis ι ℝ E, ∀ i, o i = (b i : E) := by
  have sp : ⊤ ≤ span ℝ (Set.range fun i => (b i : E)) := by
    rw [← span_span_of_tower ℤ ℝ, basis_span, IsZLattice.span_top]
  refine ⟨OrthonormalBasis.mk h sp,fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]

theorem dual_basis :
    ∃ c : Basis ι ℤ (dual M),
      (∀ x i, c.repr x i = integralPair M x (b i)) ∧ ∀ i, (c i : E) = (b i : E) := by
  classical
  obtain ⟨c,hc⟩ := Persistence.dual_basis b
  obtain ⟨o,ho⟩ := ortho_basis h
  refine ⟨c,hc,fun i => ?_⟩
  apply o.repr.injective
  ext j
  rw [o.repr_apply_apply,o.repr_apply_apply,ho,real_inner_comm (c i).val,
    ← integral_pair,← hc, Basis.repr_self, Finsupp.single_apply, orthonormal_iff_ite.mp h]
  split_ifs <;> simp_all

theorem dual_eq : dual M = M := by
  obtain ⟨c,_,same⟩ := dual_basis h
  exact (basis_span c).symm.trans (by rw [funext same,basis_span])

private theorem integral {x y : E} (hx : x ∈ M) (hy : y ∈ M) :
    ∃ z : ℤ, (z : ℝ) = ⟪x,y⟫ :=
  mem_dual.mp ((dual_eq h).symm ▸ hx) y hy

theorem line_inside (i : ι) : inside M (ℝ ∙ (b i : E)) = ℤ ∙ b i := by
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr ?right)
  case right => exact (mem_span_singleton_self (b i : E) : (b i : E) ∈ ℝ ∙ (b i : E))
  intro y hy
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (show y.val ∈ ℝ ∙ (b i : E) from hy)
  obtain ⟨z,hz⟩ := integral h (b i).property y.property
  rw [← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,h.1,one_pow,mul_one] at hz
  refine mem_span_singleton.mpr ⟨z,Subtype.ext ?_⟩
  change z • (b i : E) = y.val
  rw [← Int.cast_smul_eq_zsmul ℝ,hz,ha]

variable [MeasurableSpace E] [BorelSpace E]

theorem squared_volume (hu : Full M U) : ∃ n : ℤ, 0 < n ∧ vol M U ^ 2 = (n:ℝ) := by
  classical
  let c := Module.Free.chooseBasis ℤ (sect M U)
  choose g eg using fun i j => integral h (c i).property.1 (c j).property.1
  let G := Matrix.of g
  have eq : vol M U ^ 2 = (G.det:ℝ) := by
    rw [gram_vol hu c]
    change _ = (Int.castRingHom ℝ) G.det
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => (eg i j).symm)
  refine ⟨G.det,?_,eq⟩
  have p := eq ▸ pow_pos hu.vol_pos 2
  exact_mod_cast p

theorem normalized : Normalized M := by
  classical
  constructor
  · have eq : M = sect M ⊤ := Eq.symm (inf_eq_left.mpr (fun _ _ => trivial))
    let c := b.map (LinearEquiv.ofEq _ _ eq)
    have orth : Orthonormal ℝ (fun i => (c i : E)) := by
      have e : (fun i => (c i : E)) = fun i => (b i : E) := by
        funext i; rw [Basis.map_apply]; rfl
      rw [e]
      exact h
    have e := gram_vol full_top c
    rw [Matrix.gram_eq_one_iff_orthonormal.mpr orth,Matrix.det_one] at e
    have z : vol M ⊤ = 1 := by nlinarith [(full_top (M := M)).vol_pos]
    rw [cost,z,Real.logb_one]
  · intro U hu
    obtain ⟨n,pos,eq⟩ := squared_volume h hu
    have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.logb_nonneg (by norm_num) (by nlinarith [hu.vol_pos])

theorem cost_zero (hu : Full M U) (cut : cost M U < 1/2) : cost M U = 0 := by
  obtain ⟨n,pos,eq⟩ := squared_volume h hu
  have lt : vol M U ^ 2 < 2 := by
    rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (pow_pos hu.vol_pos 2)
      (by norm_num),Real.logb_self_eq_one (by norm_num),Real.logb_pow]
    unfold cost at cut
    norm_num
    linarith
  rw [eq] at lt
  have nlt : n < 2 := by exact_mod_cast lt
  rw [show n = 1 by omega,Int.cast_one] at eq
  have e : vol M U = 1 := by nlinarith [hu.vol_pos]
  rw [cost,e,Real.logb_one]

theorem line (i : ι) : Full M (ℝ ∙ (b i : E)) ∧ cost M (ℝ ∙ (b i : E)) = 0 := by
  have k := (full_bot (M := M)).adjoin (b i).property
  have nx : (b i : E) ∉ (⊥ : Submodule ℝ E) := h.ne_zero i
  have low := step_bound full_bot k le_sup_left (finrank_sup_span_singleton nx)
    (x := (b i : E)) ⟨(b i).property,mem_sup_right (mem_span_singleton_self _)⟩ nx
  have eq : proj ⊥ (b i : E) = (b i : E) := by rw [proj_apply]; simp
  rw [eq,h.1,Real.logb_one,(bot_cost (M := M)).2,sub_zero] at low
  rw [bot_sup_eq] at k low
  exact ⟨k,le_antisymm low ((normalized h).nonneg k)⟩

theorem outside (hu : Full M U) (cut : cost M U < 1/2) {i : ι}
    (nx : (b i : E) ∉ U) : (b i : E) ∈ Uᗮ := by
  have k := hu.adjoin (b i).property
  have q := step_bound hu k le_sup_left (finrank_sup_span_singleton nx)
    (x := (b i : E)) ⟨(b i).property,mem_sup_right (mem_span_singleton_self _)⟩ nx
  rw [cost_zero h hu cut,sub_zero] at q
  have positive : 0 < ‖proj U (b i : E)‖ := norm_pos_iff.mpr (mt proj_zero.mp nx)
  have lo : 1 ≤ ‖proj U (b i : E)‖ := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) positive,
      Real.logb_one]
    exact ((normalized h).nonneg k).trans q
  have e := norm_sq_eq_add_norm_sq_starProjection (b i : E) U
  rw [h.1,starProjection_orthogonal_val,← proj_apply] at e
  have zero : U.starProjection (b i : E) = 0 := norm_eq_zero.mp
    (by nlinarith [norm_nonneg (U.starProjection (b i : E))])
  simpa only [zero,sub_zero] using (sub_starProjection_mem_orthogonal (K := U) (b i : E))

theorem coordinate (hu : Full M U) (cut : cost M U < 1/2) :
    U = span ℝ ((fun i => (b i : E)) '' {i | (b i : E) ∈ U}) := by
  apply le_antisymm _ (span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hi))
  obtain ⟨o,ho⟩ := ortho_basis h
  intro x hx
  rw [← o.sum_repr x]
  apply sum_mem
  intro i _
  rw [o.repr_apply_apply,ho]
  by_cases hi : (b i : E) ∈ U
  · exact smul_mem _ _ (subset_span (Set.mem_image_of_mem _ hi))
  have z := (mem_orthogonal' U _).mp (outside h hu cut hi) x hx
  rw [z,zero_smul]
  exact zero_mem _

theorem contains (hu : Full M U) (cut : cost M U < 1/2) (nz : ⊥ < U) :
    ∃ i, (b i : E) ∈ U := by
  by_contra! no
  have e := coordinate h hu cut
  simp only [no,Set.ofPred_false,Set.image_empty,span_empty] at e
  exact nz.ne e.symm

end Persistence.Cubic
