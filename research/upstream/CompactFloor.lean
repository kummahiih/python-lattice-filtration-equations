import New.Heights.OneDeterminant

open Matrix Module Submodule LinearMap InnerProductSpace

/-- Use only the trivial twist, restricting the source to the span of the selected family. -/
theorem compact_selected_floor
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {y : Fin n → V} (u : V →ₗ[ℂ] H)
    (hu : Function.Injective u) (i : LinearIndependent ℂ y) {α δ : ℝ}
    (upper : ∀ σ : ℂ ≃+* ℂ, ‖σ (gram ℂ (u ∘ y)).det‖ ≤ Real.exp α)
    {e : ℕ → ℝ} (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) → Set H)
    (w : ∀ ι j, ∀ x ∈ Λ ι (j.comp (starRingEnd ℂ)), ∀ z ∈ Λ ι j, ‖j ⟪x, z⟫_ℂ‖ ≤ 1)
    (carry : ∀ ι j, ∃ m : Matrix (Fin n) (Fin n) ℂ, Real.exp (-e ι.1) ≤ ‖j (det m)‖ ∧
      ∀ a, ∑ k, m a k • u (y k) ∈ Λ ι j) : 0 ≤ α + 2 * δ := by
  let F := span ℂ (Set.range y)
  let x : Fin n → F := fun a ↦ ⟨y a, subset_span (Set.mem_range_self a)⟩
  let f := u.comp F.subtype
  have inj : Function.Injective f := hu.comp F.injective_subtype
  have ind : LinearIndependent ℂ x := LinearIndependent.of_comp F.subtype i
  have dim : finrank ℂ F = Fintype.card (Fin n) := finrank_span_eq_card i
  have unit : HeightLe 0 (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
    refine ⟨1, 0, fun _ ↦ 0, one_ne_zero, ?_, ?_, ?_⟩ <;> simp
  have ht := one_determinant (θ := fun _ ↦ ()) (H := fun _ ↦ H) (o := ())
    (fun _ ↦ f) inj ind dim upper (γ := fun _ ↦ 1) (fun _ ↦ one_ne_zero) unit he Λ 0 w
    (by simpa only [pow_zero, mul_one] using! carry)
  have nz : f.normDet ≠ 0 := fun h ↦ (normDet_eq_zero_iff_ker_ne_bot.mp h) (ker_eq_bot.mpr inj)
  apply HeightLe.nonneg
  simpa [nz, Pi.one_def] using ht
