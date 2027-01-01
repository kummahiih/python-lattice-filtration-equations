import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Persistence.Quotient
import Persistence.Saturation
import Persistence.Witness
import Persistence.Angles

/-!
CCXXIX §8 and CCXXX §2. Real inner product duality for a full
integer lattice, including complementary rational sections.
-/
noncomputable section
namespace Persistence
open Module Submodule MeasureTheory Adaptation
open scoped RealInnerProductSpace Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {U : Submodule ℝ E}

/-- The vectors pairing integrally with the entire lattice. -/
def dual (M : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) M

theorem mem_dual {x : E} :
    x ∈ dual M ↔ ∀ y ∈ M, ∃ z : ℤ, (z : ℝ) = ⟪x,y⟫ := by
  simp only [dual,LinearMap.BilinForm.mem_dualSubmodule,Submodule.mem_one,
    innerₗ_apply_apply,eq_intCast]

theorem inner_nondegenerate : LinearMap.BilinForm.Nondegenerate (innerₗ E) :=
  ⟨fun x h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h x),
   fun x h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h x)⟩

theorem inner_symm : LinearMap.BilinForm.IsSymm (innerₗ E) :=
  ⟨fun _ _ => real_inner_comm _ _⟩

variable [FiniteDimensional ℝ E]

/-- Every lattice is the integer span of a real basis. -/
theorem real_basis (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ E), span ℤ (Set.range b) = M := by
  let b := Module.finBasis ℤ M
  exact ⟨_,inferInstance,b.ofZLatticeBasis ℝ M,b.ofZLatticeBasis_span ℝ M⟩

variable [DiscreteTopology M] [IsZLattice ℝ M]

instance dual_discrete : DiscreteTopology (dual M) := by
  classical
  obtain ⟨ι,_,b,hb⟩ := real_basis M
  rw [← hb,dual,LinearMap.BilinForm.dualSubmodule_span_of_basis _ inner_nondegenerate]
  infer_instance

instance dual_lattice : IsZLattice ℝ (dual M) := by
  classical
  obtain ⟨ι,_,b,hb⟩ := real_basis M
  constructor
  rw [← hb,dual,LinearMap.BilinForm.dualSubmodule_span_of_basis _ inner_nondegenerate]
  exact ZSpan.span_top _

theorem dual_dual (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    dual (dual M) = M := by
  obtain ⟨ι,_,b,hb⟩ := real_basis M
  rw [← hb]
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _
    inner_nondegenerate inner_symm b

variable [MeasurableSpace E] [BorelSpace E]
local instance : MeasureSpace E := measureSpaceOfInnerProductSpace

theorem covolume_pair (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    ZLattice.covolume M volume * ZLattice.covolume (dual M) volume = 1 := by
  classical
  obtain ⟨ι,_,b,hb⟩ := real_basis M
  let c := LinearMap.BilinForm.dualBasis (innerₗ E) inner_nondegenerate b
  let o := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm).symm
  have ho : (volume : Measure E).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
    simp
  have cv (a : Basis ι ℝ E) :
      ZLattice.covolume (span ℤ (Set.range a)) volume = |(o.toBasis.toMatrix a).det| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (a.restrictScalars ℤ) o.toBasis,
      ho,mul_one,Basis.det_apply]
    have eq : Subtype.val ∘ a.restrictScalars ℤ = a := funext (a.restrictScalars_apply ℤ)
    rw [eq]
  have prod : (o.toBasis.toMatrix b)ᵀ * (o.toBasis.toMatrix c) = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have h : ⟪b i,c j⟫ = if i = j then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_right inner_nondegenerate inner_symm b i j
    rw [← h, ← o.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply,Basis.toMatrix_apply,Basis.toMatrix_apply]
    change o.repr (b i) k * o.repr (c j) k = _
    rw [o.repr_apply_apply,o.repr_apply_apply,real_inner_comm (b i) (o k)]
  rw [← hb,dual,LinearMap.BilinForm.dualSubmodule_span_of_basis _ inner_nondegenerate,
    cv,cv,← abs_mul,← Matrix.det_transpose (o.toBasis.toMatrix b),← Matrix.det_mul,
    prod,Matrix.det_one,abs_one]

omit [DiscreteTopology M] [IsZLattice ℝ M] in
/-- The dual section in the complementary space is the full metric
dual of the projected lattice there. Both are submodules of Uᗮ. -/
theorem dual_slice (M : Submodule ℤ E) (U : Submodule ℝ E) :
    slice (dual M) Uᗮ = dual (slice (quotient M U ⊤) Uᗮ) := by
  ext x
  have pair (y : E) : ⟪x.val,proj U y⟫ = ⟪x.val,y⟫ := by
    have orth := (mem_orthogonal' U x.val).mp x.2 _ (U.starProjection_apply_mem y)
    rw [proj_apply,inner_sub_right,orth,sub_zero]
  change x.val ∈ dual M ↔ _
  rw [mem_dual,mem_dual]
  constructor
  · intro test z hz
    obtain ⟨y,hy,eq⟩ := quotient_mem.mp (show z.val ∈ quotient M U ⊤ from hz)
    change ∃ n : ℤ, (n : ℝ) = ⟪x.val,z.val⟫
    rw [← eq,pair]
    exact test y hy.1
  · intro test y hy
    let z : Uᗮ := ⟨proj U y,sub_starProjection_mem_orthogonal y⟩
    rw [← pair]
    exact test z (show z.val ∈ quotient M U ⊤ from quotient_mem.mpr ⟨y,⟨hy,trivial⟩,rfl⟩)

omit [IsZLattice ℝ M] in
theorem full_of_slice (h : IsZLattice ℝ (slice M U)) : Full M U := by
  refine le_antisymm sect_span_le ?_
  intro x hx
  have step : (⟨x,hx⟩ : U) ∈ span ℝ (slice M U : Set U) := h.span_top.ge trivial
  have image : x ∈ (span ℝ (slice M U : Set U)).map U.subtype := ⟨⟨x,hx⟩,step,rfl⟩
  rw [map_span] at image
  apply span_mono _ image
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨hy,y.2⟩

theorem full_quotient_complement :
    Full (quotient M U ⊤) Uᗮ := by
  simpa only [block,top_inf_eq] using
    (block_full (le_top : U ≤ ⊤) le_rfl (full_top (M := M)))

theorem Full.dual (hu : Full M U) : Full (Persistence.dual M) Uᗮ := by
  have := quotient_discrete hu ⊤
  have := (full_quotient_complement (M := M) (U := U)).lattice
  apply full_of_slice
  have e := dual_slice M U
  have dualFull := IsZLattice.span_top (K := ℝ)
    (L := Persistence.dual (slice (quotient M U ⊤) Uᗮ))
  constructor
  rw [e]
  exact dualFull

theorem dual_full_iff : Full (dual M) Uᗮ ↔ Full M U := by
  refine ⟨fun h => ?_, Full.dual⟩
  simpa only [dual_dual,orthogonal_orthogonal] using h.dual

theorem volume_dual_complement (hu : Full M U) :
    vol (dual M) Uᗮ * vol M ⊤ = vol M U := by
  have := quotient_discrete hu ⊤
  have := (full_quotient_complement (M := M) (U := U)).lattice
  have inv : vol (quotient M U ⊤) Uᗮ * vol (dual M) Uᗮ = 1 := by
    rw [vol,vol,dual_slice]
    exact covolume_pair _
  have split := quotient_volume hu (full_top (M := M)) le_top le_rfl
  rw [block,top_inf_eq] at split
  rw [split,mul_comm (vol (dual M) Uᗮ),mul_assoc,inv,mul_one]

theorem cost_dual_complement (hu : Full M U) :
    cost (dual M) Uᗮ = cost M U - cost M ⊤ := by
  rw [eq_sub_iff_add_eq,cost,cost,cost,← Real.logb_mul hu.dual.vol_pos.ne'
    (full_top (M := M)).vol_pos.ne',volume_dual_complement hu]

theorem cost_dual_top : cost (dual M) ⊤ = - cost M ⊤ := by
  simpa [cost_bot] using cost_dual_complement (M := M) full_bot

theorem normalized_dual (h : Normalized M) : Normalized (dual M) := by
  constructor
  · rw [cost_dual_top,h.unit,neg_zero]
  intro A ha
  have hu : Full M Aᗮ := by simpa only [dual_dual] using ha.dual
  have eq := cost_dual_complement hu
  rw [orthogonal_orthogonal,h.unit,sub_zero] at eq
  rw [eq]
  exact h.nonneg hu

theorem normalized_dual_cost (h : Normalized M) (hu : Full M U) :
    cost (dual M) Uᗮ = cost M U := by
  rw [cost_dual_complement hu,h.unit,sub_zero]

end Persistence

namespace Persistence
open Module Submodule Adaptation
open scoped RealInnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {U : Submodule ℝ E} {p : ℕ}

def integralPair (M : Submodule ℤ E) : dual M →ₗ[ℤ] Module.Dual ℤ M :=
  LinearMap.BilinForm.dualSubmoduleToDual (innerₗ E) M

theorem integral_pair (x : dual M) (y : M) :
    (integralPair M x y : ℝ) = ⟪x.val,y.val⟫ := by
  change ((LinearMap.BilinForm.dualSubmoduleParing (innerₗ E) (N := M) x y : ℤ) : ℝ) = _
  simpa only [eq_intCast,innerₗ_apply_apply] using
    (LinearMap.BilinForm.dualSubmoduleParing_spec (innerₗ E) (N := M) x y)

/-- Reduce the actual integer-valued pairing by scalar extension on
both sides. The target consists of linear functionals on M/pM. -/
def residuePair (M : Submodule ℤ E) (p : ℕ) :
    (ZMod p ⊗[ℤ] dual M) →ₗ[ZMod p] Module.Dual (ZMod p) (ZMod p ⊗[ℤ] M) :=
  LinearMap.liftBaseChange (ZMod p)
    (((TensorProduct.AlgebraTensorModule.rid ℤ (ZMod p) (ZMod p)).compRight ℤ).comp
      ((LinearMap.baseChangeHom ℤ (ZMod p) M ℤ).comp (integralPair M)))

theorem residue_pair (x : dual M) (y : M) :
    residuePair M p (reduce p x) (reduce p y) = (integralPair M x y : ZMod p) := by
  rw [reduce_apply,reduce_apply,residuePair,LinearMap.liftBaseChange_tmul,one_smul]
  change integralPair M x y • (1 : ZMod p) = _
  rw [zsmul_eq_mul,mul_one]

/-- Annihilator in the reduction of the Euclidean dual. -/
def annihilator (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :=
  W.dualAnnihilator.comap (residuePair M p)

theorem reduce_annihilator (x : dual M) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    reduce p x ∈ annihilator W ↔
      ∀ y : M, reduce p y ∈ W → (p : ℤ) ∣ integralPair M x y := by
  rw [annihilator,mem_comap,mem_dualAnnihilator]
  constructor
  · intro test y hy
    specialize test _ hy
    rwa [residue_pair,ZMod.intCast_zmod_eq_zero_iff_dvd] at test
  · intro test t ht
    obtain ⟨y,rfl⟩ := reduce_surjective p t
    rw [residue_pair,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact test y ht

/-- Scalar multiple of the dual after the modification. -/
def scaledDual (N : Submodule ℤ E) (p : ℕ) :=
  (dual N).map (p • (LinearMap.id : E →ₗ[ℤ] E))

theorem Between.scaledDual (d : Between M N p) : Between (dual M) (scaledDual N p) p := by
  refine ⟨d.pos,?_,?_⟩
  · intro x hx
    refine ⟨x,mem_dual.mpr ?_,rfl⟩
    exact fun y hy => mem_dual.mp hx y (d.upper hy)
  · rintro _ ⟨z,hz,rfl⟩
    apply mem_dual.mpr
    intro y hy
    obtain ⟨k,hk⟩ := mem_dual.mp hz _ (d.lower y hy)
    refine ⟨k,?_⟩
    change (k : ℝ) = ⟪p • z,y⟫
    rw [hk,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
      real_inner_smul_right,real_inner_smul_left]

theorem mem_scaledDual (d : Between M N p) (x : dual M) :
    x.val ∈ scaledDual N p ↔ ∀ y : M, y.val ∈ N → (p : ℤ) ∣ integralPair M x y := by
  constructor
  · rintro ⟨z,hz,e⟩ y hy
    obtain ⟨k,hk⟩ := mem_dual.mp hz y hy
    refine ⟨k,?_⟩
    apply Int.cast_injective (α := ℝ)
    change p • z = x.val at e
    rw [integral_pair,← e,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,
      Int.cast_mul,Int.cast_natCast,hk]
  · intro test
    refine ⟨(p : ℝ)⁻¹ • x.val,mem_dual.mpr ?_,?_⟩
    · intro y hy
      let z : M := ⟨y,d.upper hy⟩
      obtain ⟨k,hk⟩ := test z hy
      have e := integral_pair x z
      rw [hk,Int.cast_mul,Int.cast_natCast] at e
      refine ⟨k,?_⟩
      change (k : ℝ) = ⟪(p : ℝ)⁻¹ • x.val,z.val⟫
      rw [real_inner_smul_left,← e,inv_mul_cancel_left₀ (Nat.cast_pos.mpr d.pos).ne']
    · change p • ((p : ℝ)⁻¹ • x.val) = x.val
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_pos.mpr d.pos).ne']

variable [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M]

omit [IsZLattice ℝ M] in
theorem preimage_mem (hp : p.Prime) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (x : M) :
    x.val ∈ preimageGrade W ↔ reduce p x ∈ W := by
  rw [← (preimage_between hp W).residual,preimage_residual hp]

/-- CCXXX §2, S(W°) = p S(W)* in the dual lattice. -/
theorem dual_preimage (hp : p.Prime) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    preimageGrade (annihilator W) = scaledDual (preimageGrade W) p := by
  have d := preimage_between hp W
  have cmp (x : dual M) : x.val ∈ preimageGrade (annihilator W) ↔
      x.val ∈ scaledDual (preimageGrade W) p := by
    simp only [preimage_mem hp,reduce_annihilator,mem_scaledDual d]
  exact le_antisymm (fun x hx =>
    (cmp ⟨x,(preimage_between hp (annihilator W)).upper hx⟩).mp hx)
    (fun x hx => (cmp ⟨x,d.scaledDual.upper hx⟩).mpr hx)

omit [FiniteDimensional ℝ E] in
theorem scaled_between (M : Submodule ℤ E) (hp : 0 < p) :
    Between (dual M) (scaledDual M p) p := by
  refine ⟨hp,fun x hx => ⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (dual M).toAddSubgroup.nsmul_mem hx p

variable [MeasurableSpace E] [BorelSpace E]

theorem scaled_cost (hp : 0 < p) (hu : Full (dual M) U) :
    cost (scaledDual M p) U = cost (dual M) U + Real.logb 2 p * dim U := by
  have d := scaled_between M hp
  have := discrete_sub d.upper
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hi := (d.bounds full_bot hu bot_le).2
  have lo := compare (d.full.mp full_bot) (d.full.mp hu) bot_le (fun _ => d.full.mpr)
    (inv_pos.mpr pos) (by
      rintro x ⟨⟨y,hy,rfl⟩,_⟩
      refine ⟨y,hy,?_⟩
      change proj ⊥ y = (p : ℝ)⁻¹ • proj ⊥ (p • y)
      rw [← Nat.cast_smul_eq_nsmul ℝ,proj_smul,inv_smul_smul₀ pos.ne'])
  rw [Real.logb_inv] at lo
  unfold dim at *
  simp only [cost_bot,finrank_bot,Nat.cast_zero] at hi lo
  linarith

theorem scaled_dual_slope (hp : 0 < p) (hu : Full M U) (lt : U < ⊤) :
    slope (scaledDual M p) ⊥ Uᗮ = Real.logb 2 p - slope M U ⊤ := by
  have := discrete_sub (scaled_between M hp).upper
  have rk : dim Uᗮ = dim (⊤ : Submodule ℝ E) - dim U := by
    apply eq_sub_of_add_eq
    unfold dim
    have e := block_rank lt.le
    rw [block,top_inf_eq] at e
    exact_mod_cast e
  have nz := (sub_pos.mpr (dim_strict lt)).ne'
  rw [slope,slope,cost_bot,show dim (⊥ : Submodule ℝ E) = 0 by simp [dim],
    scaled_cost hp hu.dual,cost_dual_complement hu,rk,sub_zero,sub_zero]
  field_simp
  ring

/-- Duality interchanges the first and last endpoint on the very
same residual history, with precisely the conventional log shift. -/
theorem first_scaled_dual (hp : 0 < p) (rank : (⊥ : Submodule ℝ E) < ⊤) :
    outgoing (scaledDual M p) ⊥ = Real.logb 2 p - incoming M ⊤ := by
  have d := scaled_between M hp
  have := discrete_sub d.upper
  have := d.lattice
  obtain ⟨U,hu,lt,e,mx⟩ := incoming_attained (M := M) rank
  obtain ⟨V,hv,pos,f,mn⟩ := outgoing_attained (M := scaledDual M p) rank
  have high : ⊥ < Uᗮ := lt_of_le_of_ne bot_le (by
    intro eq
    have := congrArg Submodule.orthogonal eq
    simp at this
    exact lt.ne this.symm)
  have low : Vᗮ < ⊤ := lt_of_le_of_ne le_top (by
    intro eq
    have := congrArg Submodule.orthogonal eq
    simp at this
    exact pos.ne this.symm)
  have hv' : Full M Vᗮ := by simpa only [dual_dual] using (d.full.mpr hv).dual
  apply le_antisymm
  · rw [← e,← scaled_dual_slope hp hu lt]
    exact mn _ (d.full.mp hu.dual) high
  · have eq := scaled_dual_slope hp hv' low
    rw [orthogonal_orthogonal,f] at eq
    linarith [mx Vᗮ hv' low]

theorem dual_endpoint (hp : p.Prime) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    outgoing (preimageGrade (annihilator W)) ⊥ =
      Real.logb 2 p - incoming (preimageGrade W) ⊤ := by
  have d := preimage_between hp W
  have := discrete_sub d.upper
  have := d.lattice
  rw [dual_preimage hp,first_scaled_dual hp.pos rank]


section Bases
variable {ι : Type} [Finite ι] (b : Basis ι ℤ M)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The basis dual to any chosen integral basis, with integer
coordinates read directly from the pairing. -/
theorem dual_basis :
    ∃ c : Basis ι ℤ (dual M), ∀ (x : dual M) i, c.repr x i = integralPair M x (b i) := by
  classical
  let a := b.ofZLatticeBasis ℝ M
  let q := LinearMap.BilinForm.dualBasis (innerₗ E) inner_nondegenerate a
  have eq : span ℤ (Set.range q) = dual M := by
    have d := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E)
      inner_nondegenerate a
    rw [show span ℤ (Set.range a) = M from b.ofZLatticeBasis_span ℝ M] at d
    exact d.symm
  let e := LinearEquiv.ofEq _ _ eq
  refine ⟨(q.restrictScalars ℤ).map e, ?_⟩
  intro x i
  apply Int.cast_injective (α := ℝ)
  rw [integral_pair,Basis.map_repr,LinearEquiv.trans_apply]
  have r := q.restrictScalars_repr_apply ℤ (e.symm x) i
  rw [eq_intCast] at r
  rw [r]
  change q.repr x.val i = _
  unfold q
  rw [LinearMap.BilinForm.dualBasis_repr_apply,
    innerₗ_apply_apply,show a i = (b i : E) from b.ofZLatticeBasis_apply ℝ M i]

variable (c : Basis ι ℤ (dual M))
    (paired : ∀ (x : dual M) i, c.repr x i = integralPair M x (b i))
include paired

omit [MeasurableSpace E] [BorelSpace E] [Finite ι] in
theorem dual_coordinates {S : Set ι} (coord : U = span ℝ (b.ofZLatticeBasis ℝ M '' S)) :
    inside (dual M) Uᗮ = span ℤ (c '' Sᶜ) := by
  ext x
  have repr (i : ι) :
      c.repr x i = 0 ↔ ⟪x.val,b.ofZLatticeBasis ℝ M i⟫ = 0 := by
    rw [paired,b.ofZLatticeBasis_apply ℝ M i,← integral_pair,Int.cast_eq_zero]
  change x.val ∈ Uᗮ ↔ _
  rw [mem_orthogonal', Basis.mem_span_image, coord]
  constructor
  · intro test i hi si
    exact (Finsupp.mem_support_iff.mp hi) ((repr i).mpr
      (test _ (subset_span (Set.mem_image_of_mem _ si))))
  · intro support
    have ker : span ℝ (b.ofZLatticeBasis ℝ M '' S) ≤ (innerₗ E x.val).ker := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (repr i).mp (by
        by_contra bad
        exact support (Finsupp.mem_support_iff.mpr bad) hi)
    exact fun _ hy => ker hy

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem dual_mod_basis [DecidableEq ι] (p : ℕ) (i : ι) :
    residuePair M p (c.baseChange (ZMod p) i) = (b.baseChange (ZMod p)).dualBasis i := by
  apply (b.baseChange (ZMod p)).ext
  intro j
  rw [Basis.dualBasis_apply,Basis.baseChange_apply,Basis.baseChange_apply]
  change residuePair M p (reduce p (c i)) (reduce p (b j)) = _
  rw [residue_pair,← paired,Basis.baseChange_repr_tmul]
  simp [Basis.repr_self,Finsupp.single_apply,eq_comm]

end Bases

omit [MeasurableSpace E] [BorelSpace E] in
/-- The reduced metric pairing identifies the two vector-space duals. -/
theorem residue_bijective (p : ℕ) : Function.Bijective (residuePair M p) := by
  let b := Module.finBasis ℤ M
  obtain ⟨c,paired⟩ := dual_basis b
  let e := (c.baseChange (ZMod p)).equiv (b.baseChange (ZMod p)).dualBasis (Equiv.refl _)
  have eq : residuePair M p = e.toLinearMap := by
    apply (c.baseChange (ZMod p)).ext
    intro i
    rw [dual_mod_basis b c paired]
    unfold e
    rw [LinearEquiv.coe_coe,Basis.equiv_apply]
    rfl
  rw [eq]
  exact e.bijective

/-- Use one and the same integral basis, together with its actual
dual, on every sufficiently cheap section of either lattice. -/
theorem Adaptation.FamilyBound.simultaneous_dual {τ : ℝ} (bound : FamilyBound M τ)
    (h : Normalized M) :
    ∃ (ι : Type) (b : Basis ι ℤ M) (c : Basis ι ℤ (dual M)),
      (∀ (x : dual M) i, c.repr x i = integralPair M x (b i)) ∧
      (∀ U, Full M U → cost M U ≤ τ → ∃ S : Set ι, inside M U = span ℤ (b '' S)) ∧
      (∀ V, Full (dual M) V → cost (dual M) V ≤ τ →
        ∃ S : Set ι, inside (dual M) V = span ℤ (c '' S)) := by
  obtain ⟨ι,b,adapt⟩ := bound.simultaneous h
  have : Finite ι := Module.Finite.finite_basis b
  obtain ⟨c,paired⟩ := dual_basis b
  refine ⟨ι,b,c,paired,?_,?_⟩
  · intro U hu cheap
    obtain ⟨S,hs,_⟩ := adapt U hu cheap
    exact ⟨S,hs⟩
  · intro V hv cheap
    have hu : Full M Vᗮ := by simpa only [dual_dual] using hv.dual
    have bound := normalized_dual_cost h hu
    rw [orthogonal_orthogonal] at bound
    obtain ⟨S,_,coord⟩ := adapt Vᗮ hu (bound.ge.trans cheap)
    exact ⟨Sᶜ,by simpa only [orthogonal_orthogonal] using dual_coordinates b c paired coord⟩

theorem simultaneous_dual (h : Normalized M) {τ : ℝ} (pos : 0 ≤ τ)
    (small : (2 * finrank ℝ E + 1) * τ ≤ 1/12) :
    ∃ (ι : Type) (b : Basis ι ℤ M) (c : Basis ι ℤ (dual M)),
      (∀ (x : dual M) i, c.repr x i = integralPair M x (b i)) ∧
      (∀ U, Full M U → cost M U ≤ τ → ∃ S : Set ι, inside M U = span ℤ (b '' S)) ∧
      (∀ V, Full (dual M) V → cost (dual M) V ≤ τ →
        ∃ S : Set ι, inside (dual M) V = span ℤ (c '' S)) :=
  Adaptation.FamilyBound.simultaneous_dual (small_family_bound h pos small) h

end Persistence
