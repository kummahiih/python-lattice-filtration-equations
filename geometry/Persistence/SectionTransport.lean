import Persistence.Finiteness

/-!
CCXXIX §8.3 and CCXXX §8. Transport the entire integral section under
a real change of coordinates. A bound on vector lengths controls all
section volumes. For a fixed preimage section its cost is continuous
under pointwise convergence to an invertible frame.
-/
noncomputable section
namespace Persistence
open Module Submodule Filter
open scoped Topology
set_option linter.unusedSectionVars false

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : Submodule ℤ E} {N : Submodule ℤ F} {U : Submodule ℝ E}

/-- Restriction to the integer modules, preserving both inclusions. -/
def transport_integral (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N) :
    M ≃ₗ[ℤ] N where
  toFun x := ⟨A x,(h _).mp x.2⟩
  invFun y := ⟨A.symm y,(h _).mpr (by rw [A.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x)
  right_inv y := Subtype.ext (A.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add A (x : E) (y : E))
  map_smul' a x := Subtype.ext (map_zsmul A a (x : E))

theorem transport_section (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N)
    (U : Submodule ℝ E) (x : E) :
    x ∈ sect M U ↔ A x ∈ sect N (U.map A.toLinearMap) :=
  and_congr (h x) ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,eq⟩; exact A.injective eq ▸ hy⟩

theorem Full.transport (hu : Full M U) (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N) :
    Full N (U.map A.toLinearMap) := by
  refine le_antisymm (span_le.mpr fun _ hy => hy.2) ?_
  conv_lhs => rw [← hu, map_span]
  exact span_mono (by rintro _ ⟨x,hx,rfl⟩; exact (transport_section A h U x).mp hx)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem transport_discrete [DiscreteTopology M] (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N) :
    DiscreteTopology N := by
  apply DiscreteTopology.of_continuous_injective (f := (transport_integral A h).symm)
  · exact (A.symm.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val).subtype_mk _
  · exact (transport_integral A h).symm.injective

variable [DiscreteTopology M]

theorem transport_lattice [DiscreteTopology N] [IsZLattice ℝ M]
    (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N) : IsZLattice ℝ N := by
  constructor
  have full : span ℝ (A.toLinearMap '' (M : Set E)) = ⊤ := by
    rw [← map_span,IsZLattice.span_top,Submodule.map_top,LinearMap.range_eq_top.mpr A.surjective]
  refine eq_top_iff.mpr (full.ge.trans (span_mono ?_))
  rintro _ ⟨x,hx,rfl⟩
  exact (h x).mp hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem vol_bot : vol M ⊥ = 1 := by
  let b := Module.finBasis ℤ (sect M ⊥)
  have he : finrank ℤ (sect M ⊥) = 0 := full_bot.rank.trans (finrank_bot ℝ E)
  have : IsEmpty (Fin (finrank ℤ (sect M ⊥))) := by rw [he]; infer_instance
  have e := gram_vol full_bot b
  rw [Matrix.det_isEmpty] at e
  nlinarith [(full_bot (M := M)).vol_pos]

/-- The operator bound survives passage to every metric quotient. -/
theorem proj_transport_le (A : E ≃ₗ[ℝ] F) {c : ℝ} (bd : ∀ x, ‖A x‖ ≤ c * ‖x‖)
    (U : Submodule ℝ E) (x : E) :
    ‖proj (U.map A.toLinearMap) (A x)‖ ≤ c * ‖proj U x‖ := by
  have eq : proj (U.map A.toLinearMap) (A (proj U x)) =
      proj (U.map A.toLinearMap) (A x) := by
    rw [proj_apply U,map_sub,map_sub,proj_zero.mpr
      (show A (U.starProjection x) ∈ U.map A.toLinearMap from
        ⟨_,U.starProjection_apply_mem x,rfl⟩),sub_zero]
  rw [← eq]
  exact (proj_len _ _).trans (bd _)

/-- Primitive extensions compute the covolume without any bound on
the basis chosen to describe a section. -/
theorem Full.vol_transport_le (hu : Full M U) (A : E ≃ₗ[ℝ] F)
    (h : ∀ x, x ∈ M ↔ A x ∈ N) {c : ℝ} (hc : 0 ≤ c) (bd : ∀ x, ‖A x‖ ≤ c * ‖x‖) :
    vol N (U.map A.toLinearMap) ≤ c ^ finrank ℝ U * vol M U := by
  let := transport_discrete A h
  refine full_bot.induct_up hu bot_le
    (fun V => vol N (V.map A.toLinearMap) ≤ c ^ finrank ℝ V * vol M V)
    (by rw [Submodule.map_bot,finrank_bot,pow_zero,vol_bot,vol_bot,one_mul]) ?_
  intro V hv _ _ ih x hx nx
  let W := V ⊔ ℝ ∙ x
  have hw : Full M W := hv.adjoin hx.1
  have step : finrank ℝ W = finrank ℝ V + 1 := finrank_sup_span_singleton nx
  obtain ⟨y,gy⟩ := generator hv hw le_sup_left step
  have sub : V.map A.toLinearMap ≤ W.map A.toLinearMap := map_mono le_sup_left
  have step' : finrank ℝ (W.map A.toLinearMap) = finrank ℝ (V.map A.toLinearMap) + 1 := by
    rw [← (W.equivMapOfInjective A.toLinearMap A.injective).finrank_eq,
      ← (V.equivMapOfInjective A.toLinearMap A.injective).finrank_eq,step]
  obtain ⟨z,gz⟩ := generator (hv.transport A h) (hw.transport A h) sub step'
  have out : A y ∉ V.map A.toLinearMap := by
    rintro ⟨w,hw,eq⟩
    exact gy.2.1 (A.injective eq ▸ hw)
  have bound := (gz.minimal ((transport_section A h W y).mp gy.1) out).trans
    (proj_transport_le A bd V y)
  change vol N (W.map A.toLinearMap) ≤ c ^ finrank ℝ W * vol M W
  rw [gz.covolume (hv.transport A h) (hw.transport A h) sub,
    gy.covolume hv hw le_sup_left,step,pow_succ]
  exact (mul_le_mul ih bound (norm_nonneg _) (mul_nonneg (pow_nonneg hc _) hv.vol_pos.le)).trans_eq
    (by ring)

/-- The same integral basis works throughout a chart of real frames. -/
theorem Full.vol_transport (hu : Full M U) (A : E ≃ₗ[ℝ] F) (h : ∀ x, x ∈ M ↔ A x ∈ N)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (sect M U)) :
    vol N (U.map A.toLinearMap) = Real.sqrt (Matrix.gram ℝ (fun i => A (b i))).det := by
  let := transport_discrete A h
  have full := hu.transport A h
  have eq := gram_vol full (b.map (transport_integral A (transport_section A h U)))
  exact (Real.sqrt_sq full.vol_pos.le).symm.trans (congrArg Real.sqrt eq)

theorem Full.tendsto_vol_transport (hu : Full M U) (A : ℕ → E ≃ₗ[ℝ] F) (A₀ : E ≃ₗ[ℝ] F)
    (ha : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (A₀ x)))
    {N : ℕ → Submodule ℤ F} {N₀ : Submodule ℤ F}
    (h : ∀ i x, x ∈ M ↔ A i x ∈ N i) (h₀ : ∀ x, x ∈ M ↔ A₀ x ∈ N₀) :
    Tendsto (fun i => vol (N i) (U.map (A i).toLinearMap)) atTop
      (𝓝 (vol N₀ (U.map A₀.toLinearMap))) := by
  let b := finBasis ℤ (sect M U)
  let f := fun g : E → F => Matrix.gram ℝ (fun i => g (b i))
  have cont : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).inner (continuous_apply _)
  have lim : Tendsto (fun i => ⇑(A i)) atTop (𝓝 ⇑A₀) := tendsto_pi_nhds.mpr ha
  have eq : (fun i => vol (N i) (U.map (A i).toLinearMap)) =
      fun i => Real.sqrt (f (A i)).det := funext fun i => hu.vol_transport _ (h i) b
  rw [eq,hu.vol_transport A₀ h₀ b]
  exact ((cont.matrix_det.tendsto _).comp lim).sqrt

theorem Full.tendsto_cost_transport (hu : Full M U) (A : ℕ → E ≃ₗ[ℝ] F) (A₀ : E ≃ₗ[ℝ] F)
    (ha : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (A₀ x)))
    {N : ℕ → Submodule ℤ F} {N₀ : Submodule ℤ F}
    (h : ∀ i x, x ∈ M ↔ A i x ∈ N i) (h₀ : ∀ x, x ∈ M ↔ A₀ x ∈ N₀) :
    Tendsto (fun i => cost (N i) (U.map (A i).toLinearMap)) atTop
      (𝓝 (cost N₀ (U.map A₀.toLinearMap))) := by
  let := transport_discrete A₀ h₀
  exact (hu.tendsto_vol_transport A A₀ ha h h₀).logb (hu.transport A₀ h₀).vol_pos.ne'

end Persistence
