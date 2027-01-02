import Persistence.SectionTransport

/-! Compact charts of independent frames. The lower Gram determinant
bound keeps the entire chart away from singular maps, uniformly on
the unit sphere. No choice of a reduced integral basis is required. -/

noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Matrix Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (b : Basis (Fin k) ℝ E) (R : ℝ)

/-- The columns need only be a real basis. -/
def frames : Set (E →L[ℝ] E) :=
  {A | (∀ i, ‖A (b i)‖ ≤ R) ∧ 1 ≤ (gram ℝ (fun i => A (b i))).det}

theorem compact_frames (pos : 0 ≤ R) : IsCompact (frames b R) := by
  let T : (Fin k → E) ≃ₗ[ℝ] (E →L[ℝ] E) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  have ct : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have col (u : Fin k → E) (i) : T u (b i) = u i := b.constr_basis ℝ u i
  have cg : Continuous (fun u : Fin k → E => (gram ℝ u).det) := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    change Continuous (fun u : Fin k → E => inner ℝ (u i) (u j))
    exact Continuous.inner (continuous_apply i) (continuous_apply j)
  let S := Metric.closedBall (0 : Fin k → E) R ∩ {u | 1 ≤ (gram ℝ u).det}
  have compact : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const cg)
  suffices T '' S = frames b R by rw [← this]; exact compact.image ct
  ext A
  obtain ⟨u,rfl⟩ := T.surjective A
  rw [show T u ∈ T '' S ↔ u ∈ S from
    ⟨by rintro ⟨v,hv,eq⟩; exact T.injective eq ▸ hv, fun hu => ⟨_,hu,rfl⟩⟩]
  simp only [S, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg pos, Set.mem_ofPred_eq, frames, col]

theorem frames_bijective {A : E →L[ℝ] E} (h : A ∈ frames b R) :
    Function.Bijective A := by
  have li := linearIndependent_of_det_gram_ne_zero (ne_of_gt (zero_lt_one.trans_le h.2))
  have top : span ℝ (Set.range fun i => A (b i)) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card li, finrank_eq_card_basis b]
  have sur : Function.Surjective A.toLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply eq_top_iff.mpr
    rw [← top]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)
  exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

theorem inverse_bound (pos : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A ∈ frames b R, ∀ x : E, ‖x‖ ≤ C * ‖A x‖ := by
  let S := frames b R ×ˢ Metric.sphere (0 : E) 1
  let f : (E →L[ℝ] E) × E → ℝ := fun z => ‖z.1 z.2‖
  have cf : Continuous f := (continuous_fst.clm_apply continuous_snd).norm
  suffices ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, d ≤ f z by
    obtain ⟨d,hd,lo⟩ := this
    refine ⟨max 1 d⁻¹, le_max_left _ _, fun A h x => ?_⟩
    by_cases zero : x = 0
    · simp [zero]
    have one : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀
        (norm_ne_zero_iff.mpr zero)]
    have low : d ≤ ‖A (‖x‖⁻¹ • x)‖ :=
      lo (A,‖x‖⁻¹ • x) ⟨h,by rwa [Metric.mem_sphere,dist_zero_right]⟩
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      le_inv_mul_iff₀ (norm_pos_iff.mpr zero),mul_comm] at low
    exact ((le_inv_mul_iff₀ hd).mpr low).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  by_cases ne : S.Nonempty
  · obtain ⟨⟨A,x⟩,⟨ha,hx⟩,hm⟩ :=
      ((compact_frames b R pos).prod (isCompact_sphere (0 : E) 1)).exists_isMinOn ne cf.continuousOn
    have nz : x ≠ 0 := by
      intro eq
      simp [eq] at hx
    refine ⟨_,norm_pos_iff.mpr (show A x ≠ 0 from ?_),fun _ hz => hm hz⟩
    exact fun z => nz ((frames_bijective b R ha).1 (z.trans (map_zero A).symm))
  exact ⟨1,one_pos,fun z hz => (ne ⟨z,hz⟩).elim⟩

/-- Select a fixed discrete label from a finite set along a subsequence. -/
theorem finite_choice_subseq {ι : Type} {S : Set ι} (hs : S.Finite)
    {P : ℕ → ι → Prop} (h : ∀ i, ∃ j ∈ S, P i j) :
    ∃ j ∈ S, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ i, P (φ i) j := by
  obtain ⟨j,hj,hf⟩ := (hs.frequently_exists (p := fun j i => P i j) (l := atTop)).mp
    (Eventually.of_forall h).frequently
  obtain ⟨φ,t,a⟩ := subseq_forall_of_frequently (x := id) (p := fun i => P i j) tendsto_id hf
  exact ⟨j,hj,φ,t,a⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- A single finite list suffices for every rational section of bounded
volume throughout the chart, including the zero and whole sections.
This statement also applies with a volume cutoff independent of price. -/
theorem finite_frame_sections (pos : 0 ≤ R) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (B : ℝ) :
    ∃ S : Set (Submodule ℝ E), S.Finite ∧
      ∀ (A : E ≃ₗ[ℝ] E), A.toLinearMap.toContinuousLinearMap ∈ frames b R →
      ∀ (M : Submodule ℤ E) [DiscreteTopology M], (∀ x, x ∈ L ↔ A x ∈ M) →
      ∀ V : Submodule ℝ E, Full M (V.map A.toLinearMap) →
        vol M (V.map A.toLinearMap) ≤ B → V ∈ S := by
  obtain ⟨C,hC,bd⟩ := inverse_bound b R pos
  refine ⟨_,finite_sections (M := L) (C ^ finrank ℝ E * B),?_⟩
  intro A ha M _ eq V full le
  have inv : ∀ x, x ∈ M ↔ A.symm x ∈ L := by
    intro x
    rw [eq,A.apply_symm_apply]
  have bound (x : E) : ‖A.symm x‖ ≤ C * ‖x‖ := by
    have e : ‖A.symm x‖ ≤ C * ‖A (A.symm x)‖ := bd _ ha _
    rwa [A.apply_symm_apply] at e
  have same : (V.map A.toLinearMap).map A.symm.toLinearMap = V :=
    (Submodule.map_symm_eq_iff A).mpr rfl
  have hh := full.transport A.symm inv
  have price := full.vol_transport_le A.symm inv (zero_le_one.trans hC) bound
  rw [same] at hh price
  exact ⟨hh,price.trans (mul_le_mul (pow_le_pow_right₀ hC (V.map A.toLinearMap).finrank_le)
    le full.vol_pos.le (by positivity))⟩

end Persistence.FirstLoss
