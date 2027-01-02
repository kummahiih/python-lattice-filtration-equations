import Persistence.Circuit
import Persistence.Quotient

/-!
CCXXX Proposition 4.2. The normal comes from the primitive generator of the
actual quotient of two saturated sections. The independence assumption is
over the reals. An integral basis is a conclusion at determinant one.
-/
noncomputable section
namespace Persistence.Adaptation
open Matrix Submodule Module Finset
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {U : Submodule ℝ E} {ι : Type} [Fintype ι]
    {v : ι → E} {a : ℝ}

/-- The hyperplane is rational in the span, which can be a proper
subspace of the ambient Euclidean space. -/
structure Hyperplane (M : Submodule ℤ E) (v : ι → E) (U : Submodule ℝ E) (a : ℝ) : Prop where
  dim : 2 ≤ Fintype.card ι
  mem : ∀ i, v i ∈ M
  independent : LinearIndependent ℝ v
  len : ∀ i, ‖v i‖ ≤ a
  full : Full M U
  le : U ≤ span ℝ (Set.range v)
  rank : finrank ℝ U + 1 = Fintype.card ι
  miss : ∀ i, v i ∉ U
  volume : vol M U ≤ a ^ (Fintype.card ι - 1)

theorem Hyperplane.positive (h : Hyperplane M v U a) : 0 < a := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by have := h.dim; omega)
  exact (norm_pos_iff.mpr (h.independent.ne_zero i)).trans_le (h.len i)

theorem Hyperplane.full_span (h : Hyperplane M v U a) :
    Full M (span ℝ (Set.range v)) := by
  refine le_antisymm sect_span_le (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨h.mem i,subset_span (Set.mem_range_self i)⟩

variable [DiscreteTopology M]

theorem Normalized.vol_ge_one (hs : Normalized M) (hu : Full M U) : 1 ≤ vol M U := by
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) hu.vol_pos,Real.logb_one]
  exact hs.nonneg hu

/-- Adjoining any integral lift outside a rational section bounds its
projected length, even when the lift is not primitive in the quotient. -/
theorem Normalized.projection_lower (hs : Normalized M) (hu : Full M U)
    {x : E} (hx : x ∈ M) (nx : x ∉ U) :
    1 ≤ vol M U * ‖proj U x‖ := by
  have hv := hu.adjoin hx
  obtain ⟨y,g⟩ := generator hu hv le_sup_left (finrank_sup_span_singleton nx)
  have bound := hs.vol_ge_one hv
  rw [g.covolume hu hv le_sup_left] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (g.minimal ⟨hx,mem_sup_right (mem_span_singleton_self _)⟩ nx) hu.vol_pos.le)

/-- CCXXX §9. The volume bound for any independent family in a
projected lattice, in all ranks. Lifting its span gives a full section,
even if the chosen family generates only a sublattice there. -/
theorem Normalized.projected_det [IsZLattice ℝ M] [DecidableEq ι]
    (hs : Normalized M) (hu : Full M U) {V : Submodule ℝ E} (uv : U ≤ V)
    (mem : ∀ i, v i ∈ quotient M U V) (li : LinearIndependent ℝ v) :
    (vol M U)⁻¹ ^ 2 ≤ (gram ℝ v).det := by
  let S := span ℝ (Set.range v)
  have := quotient_discrete hu V
  have full : Full (quotient M U V) S := by
    refine le_antisymm sect_span_le (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨mem i,subset_span (Set.mem_range_self i)⟩
  have sub := projected_le uv full
  have bound := hs.vol_ge_one (full_lift hu full)
  rw [quotient_volume hu (full_lift hu full) le_sup_left
    (sup_le uv (sub.trans inf_le_left)),block_lift (sub.trans inf_le_right)] at bound
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hu.vol_pos.le)
    ((inv_le_iff_one_le_mul₀' hu.vol_pos).mpr bound) 2).trans
      (gram_lattice full li rfl mem).1

theorem Hyperplane.projection (h : Hyperplane M v U a) (hs : Normalized M) (i : ι) :
    (a ^ (Fintype.card ι - 1))⁻¹ ≤ ‖proj U (v i)‖ := by
  apply (inv_le_iff_one_le_mul₀' (pow_pos h.positive _)).mpr
  exact (hs.projection_lower h.full (h.mem i) (h.miss i)).trans
    (mul_le_mul_of_nonneg_right h.volume (norm_nonneg _))

/-- The projections all lie on the same normal line inside the span. -/
theorem Hyperplane.normal (h : Hyperplane M v U a) (hs : Normalized M) :
    ∃ n ∈ span ℝ (Set.range v), n ∈ Uᗮ ∧ ‖n‖ = 1 ∧
      ∀ i, (a ^ (Fintype.card ι - 1))⁻¹ ≤ |⟪n,v i⟫| := by
  obtain ⟨x,g⟩ := generator h.full h.full_span h.le
    ((finrank_span_eq_card h.independent).trans h.rank.symm)
  let z := proj U x
  have pz : 0 < ‖z‖ := norm_pos_iff.mpr (mt proj_zero.mp g.2.1)
  let n := ‖z‖⁻¹ • z
  have zn : ⟪n,z⟫ = ‖z‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ pz.ne']
  have ortho : n ∈ Uᗮ := Uᗮ.smul_mem _ (sub_starProjection_mem_orthogonal x)
  refine ⟨n,(span ℝ (Set.range v)).smul_mem _ ((span ℝ (Set.range v)).sub_mem
    g.1.2 (h.le (U.starProjection_apply_mem _))),ortho,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pz),inv_mul_cancel₀ pz.ne']
  intro i
  obtain ⟨m,hm⟩ := g.2.2 (v i) ⟨h.mem i,subset_span (Set.mem_range_self i)⟩
  have dot : ⟪n,proj U (v i)⟫ = ⟪n,v i⟫ := by
    rw [proj_apply,inner_sub_right,(mem_orthogonal' U n).mp ortho _ (U.starProjection_apply_mem _),
      sub_zero]
  refine (h.projection hs i).trans_eq ?_
  rw [← dot,hm,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,
    real_inner_smul_right,zn,abs_mul,abs_of_pos pz]

omit [DiscreteTopology M] in
theorem Hyperplane.mem_iff_normal (h : Hyperplane M v U a) {n y : E}
    (inside : n ∈ span ℝ (Set.range v)) (ortho : n ∈ Uᗮ) (unit : ‖n‖ = 1)
    (hy : y ∈ span ℝ (Set.range v)) : y ∈ U ↔ ⟪n,y⟫ = 0 := by
  have zero := (mem_orthogonal' U n).mp ortho
  have e : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have out : n ∉ U := fun bad => one_ne_zero (e.symm.trans (zero n bad))
  have sp : U ⊔ ℝ ∙ n = span ℝ (Set.range v) :=
    eq_of_le_of_finrank_eq (sup_le h.le ((span_singleton_le_iff_mem _ _).mpr inside))
      (by rw [finrank_sup_span_singleton out,h.rank,finrank_span_eq_card h.independent])
  refine ⟨zero y,?_⟩
  intro dot
  obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup.mp (sp.ge hy)
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  rw [inner_add_right,zero u hu,zero_add,real_inner_smul_right,e,mul_one] at dot
  simpa [dot] using hu

variable [DecidableEq ι]

theorem Hyperplane.det (h : Hyperplane M v U a) (hs : Normalized M) :
    1 ≤ (gram ℝ v).det :=
  (one_le_pow₀ (hs.vol_ge_one h.full_span)).trans
    (gram_lattice h.full_span h.independent rfl h.mem).1

theorem Hyperplane.basis (h : Hyperplane M v U a) (hs : Normalized M)
    (e : (gram ℝ v).det = 1) :
    vol M (span ℝ (Set.range v)) = 1 ∧
      ∃ b : Basis ι ℤ (sect M (span ℝ (Set.range v))), ∀ i, (b i : E) = v i := by
  obtain ⟨low,iff⟩ := gram_lattice h.full_span h.independent rfl h.mem
  have unit : vol M (span ℝ (Set.range v)) = 1 := by
    nlinarith [hs.vol_ge_one h.full_span]
  exact ⟨unit,iff.mp (by rw [unit,one_pow,e])⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem signed_det (v : ι → E) (s : ι → ℝ) (unit : ∀ i, |s i| = 1) :
    (gram ℝ (fun i => s i • v i)).det = (gram ℝ v).det := by
  have eq : gram ℝ (fun i => s i • v i) = diagonal s * gram ℝ v * diagonal s := by
    ext i j
    rw [mul_diagonal,diagonal_mul,gram_apply,gram_apply,real_inner_smul_left,
      real_inner_smul_right,mul_comm (s j),mul_assoc]
  have sqone : (diagonal s).det ^ 2 = 1 := by
    rw [det_diagonal,← sq_abs,abs_prod]
    simp [unit]
  rw [eq,det_mul,det_mul,mul_right_comm,← sq,sqone,one_mul]

/-- Orient the columns toward the same side of the hyperplane. This
converts the individual projection bounds into a lower bound along the
all-ones direction in coefficient space, without changing determinant. -/
theorem Hyperplane.signed_rigid (h : Hyperplane M v U a) (hs : Normalized M) :
    ∃ (w : ι → E) (s : ι → ℝ), (∀ i, |s i| = 1) ∧ (∀ i, w i = s i • v i) ∧
      (∀ i, ‖w i‖ ≤ a) ∧ (gram ℝ w).det = (gram ℝ v).det ∧ 1 ≤ (gram ℝ w).det ∧
      (Fintype.card ι : ℝ)^2 * ((a ^ (Fintype.card ι - 1))⁻¹)^2 ≤ ‖∑ i, w i‖^2 ∧
      (‖∑ i, w i‖^2 ≤ (Fintype.card ι : ℝ)^2 * ((a ^ (Fintype.card ι - 1))⁻¹)^2 →
        ∀ c : ι → ℝ, (∑ i, c i • w i) ∈ U ↔ ∑ i, c i = 0) := by
  obtain ⟨n,inside,ortho,one,low⟩ := h.normal hs
  let s := fun i => if 0 ≤ ⟪n,v i⟫ then (1:ℝ) else -1
  let w := fun i => s i • v i
  have unit (i : ι) : |s i| = 1 := by unfold s; split <;> norm_num
  have det : (gram ℝ w).det = (gram ℝ v).det := signed_det v s unit
  refine ⟨w,s,unit,fun _ => rfl,?_,det,det.symm ▸ h.det hs,?_⟩
  · intro i
    rw [norm_smul,Real.norm_eq_abs,unit,one_mul]
    exact h.len i
  have dot (i : ι) : ⟪n,w i⟫ = |⟪n,v i⟫| := by
    rw [real_inner_smul_right]
    unfold s
    split
    · rename_i ge
      rw [one_mul,abs_of_nonneg ge]
    · rename_i ng
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge ng)]
  let b := (a ^ (Fintype.card ι - 1))⁻¹
  have pb : 0 < b := inv_pos.mpr (pow_pos h.positive _)
  have lo (i : ι) : b ≤ ⟪n,w i⟫ := (low i).trans_eq (dot i).symm
  have eq : ∑ _i : ι, b = (Fintype.card ι : ℝ) * b := by simp
  have cs := (le_abs_self _).trans (abs_real_inner_le_norm n (∑ i, w i))
  rw [one,one_mul,inner_sum] at cs
  have lb : ∑ _i : ι, b ≤ ∑ i, ⟪n,w i⟫ := sum_le_sum (fun i _ => lo i)
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by change 0 ≤ (Fintype.card ι : ℝ) * b; positivity)
      (eq.ge.trans (lb.trans cs)) 2
  intro upper c
  rw [← mul_pow,← eq] at upper
  have norm := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) upper
  have same (i : ι) : b = ⟪n,w i⟫ :=
    (sum_eq_sum_iff_of_le (fun j _ => lo j)).mp (le_antisymm lb (cs.trans norm)) i (mem_univ i)
  have incl (i : ι) : w i ∈ span ℝ (Set.range v) :=
    (span ℝ (Set.range v)).smul_mem _ (subset_span (Set.mem_range_self i))
  rw [h.mem_iff_normal inside ortho one (y := ∑ i, c i • w i)
    ((span ℝ (Set.range v)).sum_mem fun i _ =>
      (span ℝ (Set.range v)).smul_mem _ (incl i)),inner_sum]
  simp only [real_inner_smul_right,← same,← sum_mul,mul_eq_zero,pb.ne',or_false]

theorem Hyperplane.signed (h : Hyperplane M v U a) (hs : Normalized M) :
    ∃ (w : ι → E) (s : ι → ℝ), (∀ i, |s i| = 1) ∧ (∀ i, w i = s i • v i) ∧
      (∀ i, ‖w i‖ ≤ a) ∧ (gram ℝ w).det = (gram ℝ v).det ∧ 1 ≤ (gram ℝ w).det ∧
      (Fintype.card ι : ℝ)^2 * ((a ^ (Fintype.card ι - 1))⁻¹)^2 ≤ ‖∑ i, w i‖^2 := by
  obtain ⟨w,s,unit,form,len,det,one,low,_⟩ := h.signed_rigid hs
  exact ⟨w,s,unit,form,len,det,one,low⟩

end Persistence.Adaptation
