import Persistence.Endpoints

/-! Realize the actual projected grade as a full lattice in the
Euclidean block. Rational sections, their covolumes and all supporting
prices agree with the ambient calculation. -/
noncomputable section
namespace Persistence
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {U V A : Submodule ℝ E}

def onBlock (M : Submodule ℤ E) (U V : Submodule ℝ E) : Submodule ℤ (block U V) :=
  slice (quotient M U V) (block U V)

theorem mem_onBlock {x : block U V} :
    x ∈ onBlock M U V ↔ ∃ z ∈ sect M V, proj U z = x.val := quotient_mem

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slice_section (M : Submodule ℤ E) (A : Submodule ℝ E) (S : Submodule ℝ A) :
    (sect (slice M A) S).map (A.subtype.restrictScalars ℤ) = sect M (S.map A.subtype) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.1,y,hy.2,rfl⟩
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨hx,hy⟩,rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem full_slice_iff {S : Submodule ℝ A} :
    Full (slice M A) S ↔ Full M (S.map A.subtype) := by
  unfold Full
  rw [← slice_section]
  have e := map_injective_of_injective A.injective_subtype
  rw [← e.eq_iff, map_span]
  rfl

variable [DiscreteTopology M]

theorem vol_slice {S : Submodule ℝ A} (h : Full (slice M A) S) :
    vol (slice M A) S = vol M (S.map A.subtype) := by
  classical
  have k := full_slice_iff.mp h
  let f := A.subtype.restrictScalars ℤ
  let L := sect (slice M A) S
  let e : L ≃ₗ[ℤ] sect M (S.map A.subtype) :=
    (L.equivMapOfInjective f A.injective_subtype).trans (LinearEquiv.ofEq _ _ (slice_section M A S))
  let b := Module.Free.chooseBasis ℤ L
  apply (sq_eq_sq₀ h.vol_pos.le k.vol_pos.le).mp
  rw [gram_vol h b,gram_vol k (b.map e)]
  congr 1

theorem score_slice {S : Submodule ℝ A} (h : Full (slice M A) S) (s : ℝ) :
    score (slice M A) S s = score M (S.map A.subtype) s := by
  have e := (S.equivMapOfInjective A.subtype A.injective_subtype).finrank_eq
  rw [score,score,cost,cost,vol_slice h,dim,dim,e]

theorem supports_slice (inc : ∀ X, Full M X → X ≤ A) (S : Submodule ℝ A) (s : ℝ) :
    Supports (slice M A) S s ↔ Supports M (S.map A.subtype) s := by
  constructor
  · intro l
    refine ⟨full_slice_iff.mp l.1,fun X hx => ?_⟩
    have e : (X.comap A.subtype).map A.subtype = X := by
      rw [map_comap_subtype,inf_eq_right.mpr (inc X hx)]
    have k : Full (slice M A) (X.comap A.subtype) :=
      full_slice_iff.mpr (by rw [e]; exact hx)
    have b := l.2 _ k
    rwa [score_slice l.1,score_slice k,e] at b
  · intro r
    have h := full_slice_iff.mpr r.1
    refine ⟨h,fun X hx => ?_⟩
    rw [score_slice h,score_slice hx]
    exact r.2 _ (full_slice_iff.mp hx)

variable [IsZLattice ℝ M]
theorem onBlock_discrete (hu : Full M U) (V : Submodule ℝ E) :
    DiscreteTopology (onBlock M U V) := by
  have := quotient_discrete hu V
  unfold onBlock
  infer_instance

theorem onBlock_lattice (hu : Full M U) (hv : Full M V) (uv : U ≤ V) :
    letI := onBlock_discrete hu V
    IsZLattice ℝ (onBlock M U V) := by
  have := quotient_discrete hu V
  exact (block_full uv le_rfl hv).lattice

theorem onBlock_cost (hu : Full M U) (hv : Full M V) (uv : U ≤ V) :
    cost (onBlock M U V) ⊤ = cost M V - cost M U := by
  have := quotient_discrete hu V
  have h : Full (onBlock M U V) ⊤ :=
    full_slice_iff.mpr (by rw [map_subtype_top]; exact block_full uv le_rfl hv)
  rw [← quotient_cost hu hv uv le_rfl, cost,onBlock,vol_slice h,map_subtype_top,cost]

theorem onBlock_mean (hu : Full M U) (hv : Full M V) (uv : U ≤ V) :
    slope (onBlock M U V) ⊥ ⊤ = slope M U V := by
  have := onBlock_discrete hu V
  have e : dim (⊤ : Submodule ℝ (block U V)) = dim V - dim U := by
    rw [eq_sub_iff_add_eq]
    unfold dim
    rw [finrank_top,← Nat.cast_add,block_rank uv]
  rw [slope,slope,cost_bot,sub_zero,onBlock_cost hu hv uv,e]
  simp [dim]

theorem onBlock_support (hu : Full M U) (uv : U ≤ V)
    (S : Submodule ℝ (block U V)) (s : ℝ) :
    Supports (onBlock M U V) S s ↔
      Supports (quotient M U V) (S.map (block U V).subtype) s := by
  have := quotient_discrete hu V
  exact supports_slice (fun _ h => projected_le uv h) S s

theorem onBlock_semistable (hu : Full M U) (hv : Full M V) (uv : U ≤ V) :
    Semistable (onBlock M U V) ↔ BlockSemistable M U V := by
  let G := onBlock M U V
  have := onBlock_discrete hu V
  have := onBlock_lattice hu hv uv
  have eq : Semistable G ↔ Supports G ⊥ (slope G ⊥ ⊤) := by
    constructor
    · refine fun h => ⟨full_bot,fun S hs => ?_⟩
      rcases (bot_le : ⊥ ≤ S).eq_or_lt with e|lt
      · rw [e]
      exact (slope_right lt _).mp (h S hs lt)
    · exact fun h S hs lt => (slope_right lt _).mpr (h.2 S hs)
  rw [eq,onBlock_mean hu hv uv,onBlock_support hu uv,Submodule.map_bot,
    block_support hu uv,projected_support hu le_rfl uv]
  simp only [block,inf_orthogonal_eq_bot]

theorem block_nonzero (uv : U < V) :
    (⊥ : Submodule ℝ (block U V)) < ⊤ := by
  apply bot_lt_iff_ne_bot.mpr
  intro eq
  have r := block_rank uv.le
  have z : finrank ℝ (block U V) = 0 := by
    rw [← finrank_top (R := ℝ),eq,finrank_bot]
  have lt := finrank_lt_finrank_of_lt uv
  omega

theorem support_incoming (nz : (⊥ : Submodule ℝ E) < ⊤) (s : ℝ) :
    Supports M ⊤ s ↔ incoming M ⊤ ≤ s := by
  obtain ⟨U,hu,lt,e,mx⟩ := incoming_attained (M := M) nz
  constructor
  · intro l
    exact e.ge.trans ((slope_left lt s).mpr (l.2 _ hu))
  · intro b
    refine ⟨full_top,fun X hx => ?_⟩
    rcases (le_top : X ≤ ⊤).eq_or_lt with e|lt
    · rw [e]
    exact (slope_left lt s).mp ((mx X hx lt).trans b)

theorem support_outgoing (nz : (⊥ : Submodule ℝ E) < ⊤) (s : ℝ) :
    Supports M ⊥ s ↔ s ≤ outgoing M ⊥ := by
  obtain ⟨U,hu,lt,e,mn⟩ := outgoing_attained (M := M) nz
  constructor
  · intro l
    exact ((slope_right lt s).mpr (l.2 _ hu)).trans e.le
  · intro b
    refine ⟨full_bot,fun X hx => ?_⟩
    rcases (bot_le : ⊥ ≤ X).eq_or_lt with e|lt
    · rw [e]
    exact (slope_right lt s).mp (b.trans (mn X hx lt))

theorem last_onBlock (hu : Full M U) (hv : Full M V) (uv : U < V) :
    lastSlope M U V = incoming (onBlock M U V) ⊤ := by
  have := onBlock_discrete hu V
  have := onBlock_lattice hu hv uv.le
  have eq (s : ℝ) : lastSlope M U V ≤ s ↔ incoming (onBlock M U V) ⊤ ≤ s := by
    rw [← last_iff hu hv uv,← support_incoming (block_nonzero uv),onBlock_support hu uv.le,
      map_subtype_top]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem first_onBlock (hu : Full M U) (hv : Full M V) (uv : U < V) :
    firstSlope M U V = outgoing (onBlock M U V) ⊥ := by
  have := onBlock_discrete hu V
  have := onBlock_lattice hu hv uv.le
  have eq (s : ℝ) : s ≤ firstSlope M U V ↔ s ≤ outgoing (onBlock M U V) ⊥ := by
    rw [← first_iff hu hv uv,← support_outgoing (block_nonzero uv),onBlock_support hu uv.le,
      Submodule.map_bot,block,inf_orthogonal_eq_bot]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

end Persistence
