import Persistence.CompactFrames
import Persistence.FirstLossLimit

/-!
CCXXX §8. On one fixed integral chart, the choice of a missing section
is finite at bounded price. This permits a limit even though the
witnessing sections and frames may both vary along the sequence.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Matrix Filter Topology Adaptation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} {k n : ℕ} {b : Basis (Fin k) ℝ E} {V : Submodule ℝ E}
    {A : E ≃ₗ[ℝ] E} {δ B : ℝ}

theorem Realizes.bounded (r : Realizes n L b V A δ) (le : δ ≤ B) :
    A.toLinearMap.toContinuousLinearMap ∈ frames b (2 ^ B) := by
  obtain ⟨M,d,l,v,_,col,c⟩ := r
  change (∀ i, ‖A (b i)‖ ≤ (2:ℝ) ^ B) ∧ 1 ≤ (gram ℝ (fun i => A (b i))).det
  simp only [col]
  refine ⟨fun i => (c.length i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) le),?_⟩
  have top : span ℝ (Set.range fun i => (v i : E)) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_span_eq_card c.independent,Fintype.card_fin,c.rank])
  exact (one_le_pow₀ (c.normal.vol_ge_one full_top)).trans
    (gram_lattice full_top c.independent top (fun i => (v i).property)).1

theorem Realizes.integral (r : Realizes n L b V A δ) :
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
  obtain ⟨M,d,l,v,h,_⟩ := r
  have inv : ∀ x, x ∈ M ↔ A.symm x ∈ L := by
    intro x
    rw [h,A.apply_symm_apply]
  let := transport_discrete A.symm inv
  exact ⟨this,transport_lattice A.symm inv⟩

theorem finite_config_sections (n : ℕ) (b : Basis (Fin k) ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (B : ℝ) :
    ∃ S : Set (Submodule ℝ E), S.Finite ∧
      ∀ V A δ, Realizes n L b V A δ → δ ≤ B → V ∈ S := by
  obtain ⟨S,hs,all⟩ := finite_frame_sections b (2 ^ B) (by positivity) L
    (2 ^ (B * (k : ℝ)))
  refine ⟨S,hs,?_⟩
  intro V A δ r le
  have h := r.bounded le
  obtain ⟨M,d,l,v,eq,_,c⟩ := r
  apply all A h M eq V c.full
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) c.full.vol_pos (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  apply c.price.trans
  have rk := (V.map A.toLinearMap).finrank_le.trans c.rank.le
  exact mul_le_mul le (by unfold dim; exact_mod_cast rk)
    (by unfold dim; positivity) (c.nonneg.trans le)

/-- A fixed chart and frame determine the actual lattice and vectors.
Thus separate limits for two sections give one common configuration. -/
theorem Realizes.common {W : Submodule ℝ E} (r : Realizes n L b V A δ)
    (s : Realizes n L b W A δ) :
    ∃ (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M) (v : Fin k → M),
      Config n v (V.map A.toLinearMap) δ ∧ Config n v (W.map A.toLinearMap) δ := by
  obtain ⟨M,d,l,v,h,hv,c⟩ := r
  obtain ⟨N,_,_,w,g,hw,c'⟩ := s
  have eq : N = M := by
    ext x
    obtain ⟨y,rfl⟩ := A.surjective x
    rw [← h,← g]
  subst N
  have same : w = v := funext fun j => Subtype.ext ((hw j).symm.trans (hv j))
  exact ⟨M,d,l,v,c,same ▸ c'⟩

/-- Extract a convergent sequence of frames, with two fixed sections.
The predicate can, for example, require different sections. It concerns
the discrete data alone, so no limiting incidence assumption is needed. -/
theorem chart_limit {u : ℕ → ℝ} (lim : Tendsto u atTop (𝓝 δ)) (cap : ∀ i, u i ≤ B)
    {P : Submodule ℝ E → Submodule ℝ E → Prop}
    (seq : ∀ i, ∃ V W A, Realizes n L b V A (u i) ∧ Realizes n L b W A (u i) ∧ P V W) :
    ∃ V W A, Realizes n L b V A δ ∧ Realizes n L b W A δ ∧ P V W := by
  obtain ⟨_,_,_,r,_⟩ := seq 0
  obtain ⟨d,l⟩ := r.integral
  obtain ⟨S,hs,all⟩ := finite_config_sections n b L B
  have bounded (i) : ∃ q ∈ S ×ˢ S, ∃ A, Realizes n L b q.1 A (u i) ∧
      Realizes n L b q.2 A (u i) ∧ P q.1 q.2 := by
    obtain ⟨V,W,A,h,g,t⟩ := seq i
    exact ⟨(V,W),⟨all V A _ h (cap i),all W A _ g (cap i)⟩,A,h,g,t⟩
  obtain ⟨⟨V,W⟩,_,φ,tφ,s⟩ := finite_choice_subseq (hs.prod hs) bounded
  choose A ha ga pa using s
  let T (i : ℕ) := (A i).toLinearMap.toContinuousLinearMap
  have ok (i) : T i ∈ frames b (2 ^ B) := (ha i).bounded (cap _)
  obtain ⟨T₀,ht,ψ,hψ,tψ⟩ := (compact_frames b (2 ^ B) (by positivity)).tendsto_subseq ok
  let A₀ := LinearEquiv.ofBijective T₀.toLinearMap (frames_bijective _ _ ht)
  have conv (x : E) : Tendsto (fun i => (A ∘ ψ) i x) atTop (𝓝 (A₀ x)) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto T₀).comp tψ
  have t := (lim.comp tφ).comp hψ.tendsto_atTop
  exact ⟨V,W,A₀,limit_config (A ∘ ψ) A₀ conv t (fun i => ha (ψ i)),
    limit_config (A ∘ ψ) A₀ conv t (fun i => ga (ψ i)),pa 0⟩

end Persistence.FirstLoss
