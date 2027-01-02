import Persistence.SectionTransport
import Persistence.FirstLossRadius

/-!
CCXXX §8. The closed conditions in a fixed integral chart. Only the
real frame and the price vary. The lattice at the limit is constructed
as the image of the chart lattice under the limiting frame.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Filter Adaptation
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} {k n : ℕ} {b : Basis (Fin k) ℝ E} {V : Submodule ℝ E}

/-- A realization of the fixed chart data. The coordinate basis is
real. Its integer span can be a proper sublattice of the chart lattice. -/
def Realizes (n : ℕ) (L : Submodule ℤ E) (b : Basis (Fin k) ℝ E) (V : Submodule ℝ E)
    (A : E ≃ₗ[ℝ] E) (δ : ℝ) :=
  ∃ (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M) (v : Fin k → M),
    (∀ x, x ∈ L ↔ A x ∈ M) ∧ (∀ j, A (b j) = (v j : E)) ∧
    Config n v (V.map A.toLinearMap) δ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem transport_primitive {M N : Submodule ℤ E} (A : E ≃ₗ[ℝ] E)
    (h : ∀ x, x ∈ M ↔ A x ∈ N) {u : M} {v : N} (eq : A u = (v : E))
    (prim : inside M (ℝ ∙ (u : E)) = ℤ ∙ u) :
    inside N (ℝ ∙ (v : E)) = ℤ ∙ v := by
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr (mem_span_singleton_self _))
  intro y hy
  let w : M := (transport_integral A h).symm y
  have ew : A w = (y : E) := A.apply_symm_apply _
  have mem : w ∈ inside M (ℝ ∙ (u : E)) := by
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (show (y : E) ∈ ℝ ∙ (v : E) from hy)
    exact mem_span_singleton.mpr ⟨c,A.injective (by rw [map_smul,eq,hc]; exact ew.symm)⟩
  rw [prim] at mem
  obtain ⟨z,hz⟩ := mem_span_singleton.mp mem
  refine mem_span_singleton.mpr ⟨z,Subtype.ext ?_⟩
  change z • (v : E) = (y : E)
  rw [← eq,← map_zsmul]
  exact (congrArg A (show z • (u : E) = (w : E) from congrArg Subtype.val hz)).trans ew

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every rational span at the limit is the image of a fixed rational
span. This retains semistability on all sections of the limiting lattice. -/
theorem normalized_limit (A : ℕ → E ≃ₗ[ℝ] E) (A₀ : E ≃ₗ[ℝ] E)
    (ha : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (A₀ x)))
    {M : ℕ → Submodule ℤ E} {M₀ : Submodule ℤ E}
    (h : ∀ i x, x ∈ L ↔ A i x ∈ M i) (h₀ : ∀ x, x ∈ L ↔ A₀ x ∈ M₀)
    (norm : ∀ i, Normalized (M i)) : Normalized M₀ := by
  constructor
  · have top := (full_top (M := L)).tendsto_cost_transport A A₀ ha h h₀
    simp only [Submodule.map_top,LinearMap.range_eq_top.mpr A₀.surjective,
      fun i => (LinearMap.range_eq_top (f := (A i).toLinearMap)).mpr (A i).surjective,
      fun i => (norm i).unit] at top
    exact tendsto_nhds_unique top tendsto_const_nhds
  · intro W hw
    have hu := hw.transport A₀.symm (N := L) (by intro x; rw [h₀,A₀.apply_symm_apply])
    have lim := hu.tendsto_cost_transport A A₀ ha h h₀
    have eq : (W.map A₀.symm.toLinearMap).map A₀.toLinearMap = W :=
      (Submodule.map_symm_eq_iff A₀).mp rfl
    rw [eq] at lim
    exact ge_of_tendsto lim (Eventually.of_forall fun i => (norm i).nonneg (hu.transport _ (h i)))

/-- Closedness in a fixed chart, with no primitivity, volume, or
semistability hypothesis on the limiting image. -/
theorem limit_config (A : ℕ → E ≃ₗ[ℝ] E) (A₀ : E ≃ₗ[ℝ] E)
    (ha : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (A₀ x)))
    {δi : ℕ → ℝ} {δ : ℝ} (hd : Tendsto δi atTop (𝓝 δ))
    (seq : ∀ i, Realizes n L b V (A i) (δi i)) : Realizes n L b V A₀ δ := by
  choose M d l w h hw c using seq
  let M₀ := L.map (A₀.toLinearMap.restrictScalars ℤ)
  have h₀ (x : E) : x ∈ L ↔ A₀ x ∈ M₀ := by
    refine ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,eq⟩
    exact A₀.injective eq ▸ hy
  let d₀ := transport_discrete A₀ h₀
  let l₀ := transport_lattice A₀ h₀
  have hb (j : Fin k) : b j ∈ L :=
    (h 0 _).mpr (by rw [hw 0 j]; exact (w 0 j).property)
  let v : Fin k → M₀ := fun j => ⟨A₀ (b j),(h₀ _).mp (hb j)⟩
  have li : LinearIndependent ℝ (fun j => (v j : E)) :=
    (b.map A₀).linearIndependent
  have full : Full L V := by
    have hu := (c 0).full.transport (A 0).symm (N := L)
      (by intro x; rw [h 0,(A 0).apply_symm_apply])
    have eq : (V.map (A 0).toLinearMap).map (A 0).symm.toLinearMap = V :=
      (Submodule.map_symm_eq_iff (A 0)).mpr rfl
    rwa [eq] at hu
  refine ⟨M₀,d₀,l₀,v,h₀,fun _ => rfl,(c 0).lower,(c 0).upper,(c 0).rank,
    normalized_limit A A₀ ha h h₀ (fun i => (c i).normal),li,?_,?_,full.transport A₀ h₀,?_,?_,?_⟩
  · intro j
    let B := (A 0).symm.trans A₀
    have hh (x : E) : x ∈ M 0 ↔ B x ∈ M₀ := by
      change x ∈ M 0 ↔ A₀ ((A 0).symm x) ∈ M₀
      rw [← h₀,h 0,(A 0).apply_symm_apply]
    apply transport_primitive B hh _ ((c 0).primitive j)
    rw [← hw 0 j]
    exact congrArg A₀ ((A 0).symm_apply_apply _)
  · intro j
    have lim := ((ha (b j)).norm).logb (b := 2)
      (norm_ne_zero_iff.mpr (li.ne_zero j))
    exact le_of_tendsto_of_tendsto lim hd (Eventually.of_forall fun i => by
      simpa only [← hw i j] using (c i).short j)
  · have nz : V ≠ ⊥ := fun e => (c 0).nonzero.ne (by rw [e,Submodule.map_bot])
    exact bot_lt_iff_ne_bot.mpr fun eq => nz (map_injective_of_injective
      (f := A₀.toLinearMap) A₀.injective (eq.trans (Submodule.map_bot _).symm))
  · intro j mem
    obtain ⟨y,hy,eq⟩ := mem
    exact (c 0).miss j ⟨y,hy,by rw [A₀.injective (show A₀ y = A₀ (b j) from eq)]; exact hw 0 j⟩
  · have dimA (B : E ≃ₗ[ℝ] E) : dim (V.map B.toLinearMap) = dim V := by
      rw [dim,dim,(V.equivMapOfInjective B.toLinearMap B.injective).finrank_eq]
    rw [dimA]
    refine le_of_tendsto_of_tendsto (full.tendsto_cost_transport A A₀ ha h h₀)
      (hd.mul tendsto_const_nhds) (Eventually.of_forall ?_)
    intro i
    simpa only [dimA] using (c i).price

end Persistence.FirstLoss
