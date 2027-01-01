import Persistence.Finiteness

/-! Orthogonal quotients, the projected lattice and its full sections. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} {U V W T : Submodule ℝ E}

def block (U V : Submodule ℝ E) := V ⊓ Uᗮ
def quotient (M : Submodule ℤ E) (U V : Submodule ℝ E) := (project M U V).range

theorem mem_block (h : U ≤ V) {x : E} : proj U x ∈ block U V ↔ x ∈ V := by
  constructor
  · intro hx
    simpa using V.add_mem hx.1 (h (U.starProjection_apply_mem x))
  · intro hx
    exact ⟨V.sub_mem hx (h (U.starProjection_apply_mem x)),sub_starProjection_mem_orthogonal x⟩

theorem block_mono (h : V ≤ W) : block U V ≤ block U W := inf_le_inf_right _ h

theorem block_rank (h : U ≤ V) :
    finrank ℝ (block U V) + finrank ℝ U = finrank ℝ V := by
  have sup : block U V ⊔ U = V := by
    refine le_antisymm (sup_le inf_le_left h) ?_
    intro x hx
    exact mem_sup.mpr ⟨_,(mem_block h).mpr hx,_,U.starProjection_apply_mem x,sub_add_cancel _ _⟩
  have inf : block U V ⊓ U = ⊥ :=
    eq_bot_mono (inf_le_inf_right U (show block U V ≤ Uᗮ from inf_le_right))
      U.orthogonal_disjoint.symm.eq_bot
  have e := (block U V).finrank_sup_add_finrank_inf_eq U
  rw [sup,inf,finrank_bot,add_zero] at e
  exact e.symm

theorem project_twice (h : U ≤ V) (x : E) :
    proj (block U V) (proj U x) = proj V x := by
  have e : proj U x - proj V x = proj U (V.starProjection x) := by
    have q : proj U (proj V x) = proj V x := by
      have m : proj V x ∈ Uᗮ := orthogonal_le h (sub_starProjection_mem_orthogonal x)
      rw [proj_apply U, starProjection_apply,orthogonalProjectionOnto_apply_of_mem_orthogonal m]
      simp
    rw [← q, ← map_sub, proj_apply V,sub_sub_cancel]
  have hv : proj U x - proj V x ∈ block U V := by
    rw [e]
    exact (mem_block h).mpr (V.starProjection_apply_mem _)
  have he : proj V x ∈ (block U V)ᗮ :=
    orthogonal_le (show block U V ≤ V from inf_le_left) (sub_starProjection_mem_orthogonal _)
  have hh := eq_starProjection_of_mem_orthogonal (u := proj U x) hv (by
    rw [sub_sub_cancel]; exact he)
  rw [proj_apply (block U V),hh, sub_sub_cancel]

theorem quotient_mem {x : E} : x ∈ quotient M U V ↔ ∃ z ∈ sect M V, proj U z = x :=
  ⟨by rintro ⟨z,rfl⟩; exact ⟨z,z.2,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩⟩

theorem quotient_section (h : U ≤ T) (k : T ≤ V) :
    sect (quotient M U V) (block U T) = quotient M U T := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx.1
    exact quotient_mem.mpr ⟨z,⟨hz.1,(mem_block h).mp hx.2⟩,rfl⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx
    exact ⟨quotient_mem.mpr ⟨z,⟨hz.1,k hz.2⟩,rfl⟩,(mem_block h).mpr hz.2⟩

theorem block_full (h : U ≤ T) (k : T ≤ V) (ht : Full M T) :
    Full (quotient M U V) (block U T) := by
  let f : E →ₗ[ℝ] E := LinearMap.id - U.starProjection.toLinearMap
  have eq : (quotient M U T : Set E) = f '' (sect M T : Set E) :=
    Set.ext fun _ => quotient_mem
  refine le_antisymm sect_span_le ?_
  rw [quotient_section h k,eq,← map_span,show span ℝ (sect M T : Set E) = T from ht]
  intro x hx
  refine ⟨x,hx.1,?_⟩
  change proj U x = x
  rw [proj_apply,starProjection_apply,orthogonalProjectionOnto_apply_of_mem_orthogonal
    (show x ∈ Uᗮ from hx.2)]
  simp


variable [DiscreteTopology M] [IsZLattice ℝ M]

theorem quotient_discrete (hu : Full M U) (V : Submodule ℝ E) :
    DiscreteTopology (quotient M U V) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [Metric.isOpen_iff]
  rintro _ rfl
  refine ⟨(2:ℝ) ^ outgoing M U,by positivity,?_⟩
  intro y hy
  by_contra bad
  have ne : y.val ≠ 0 := fun eq => bad (Subtype.ext eq)
  obtain ⟨x,hx,eq⟩ := quotient_mem.mp y.2
  have nx : x ∉ U := fun h => ne (eq.symm.trans (proj_zero.mpr h))
  have lt : U < U ⊔ ℝ ∙ x := lt_of_le_of_ne le_sup_left (fun e =>
    nx (e.ge (mem_sup_right (mem_span_singleton_self _))))
  obtain ⟨_,_,_,_,mn⟩ := outgoing_attained (M := M) (lt_of_lt_of_le lt le_top)
  have sw := (slope_right lt _).mp (mn _ (hu.adjoin hx.1) lt)
  have hi := step_bound hu (hu.adjoin hx.1) lt.le (finrank_sup_span_singleton nx)
    (x := x) ⟨hx.1,mem_sup_right (mem_span_singleton_self _)⟩ nx
  have hr : dim (U ⊔ ℝ ∙ x) = dim U + 1 := by
    unfold dim; rw [finrank_sup_span_singleton nx,Nat.cast_add,Nat.cast_one]
  rw [score,score,hr] at sw
  rw [eq] at hi
  rw [Metric.mem_ball,dist_zero_right] at hy
  have small := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2)
    (norm_pos_iff.mpr ne)).mpr hy
  linarith

theorem Generates.image {x : E} (g : Generates M T W x) (ut : U ≤ T)
    (tw : T ≤ W) (wv : W ≤ V) :
    Generates (quotient M U V) (block U T) (block U W) (proj U x) := by
  refine ⟨?_,fun h => g.2.1 ((mem_block ut).mp h),?_⟩
  · rw [quotient_section (ut.trans tw) wv]
    exact quotient_mem.mpr ⟨x,g.1,rfl⟩
  · intro y hy
    rw [quotient_section (ut.trans tw) wv] at hy
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hy
    rw [project_twice ut,project_twice ut]
    exact g.2.2 z hz

/-- All ranks. The metric quotient is the actual projected integer subgroup.
The surrounding upper section V may be larger than the tested section T. -/
theorem quotient_cost (hu : Full M U) (ht : Full M T) (ut : U ≤ T) (tv : T ≤ V) :
    cost (quotient M U V) (block U T) = cost M T - cost M U := by
  have := quotient_discrete hu V
  refine hu.induct_up ht ut
    (fun W => cost (quotient M U V) (block U W) = cost M W - cost M U) ?_ ?_
  · rw [block, inf_orthogonal_eq_bot, cost_bot, sub_self]
  intro W hw uw wt prev x hx nx
  have w' := hw.adjoin hx.1
  have sub : W ≤ W ⊔ ℝ ∙ x := le_sup_left
  have v : W ⊔ ℝ ∙ x ≤ V := sup_le (wt.trans tv) ((span_singleton_le_iff_mem _ _).mpr (tv hx.2))
  obtain ⟨z,g⟩ := generator hw w' sub (finrank_sup_span_singleton nx)
  have j := (g.image uw sub v).increment (block_full uw (wt.trans tv) hw)
    (block_full (uw.trans sub) v w') (block_mono sub)
  rw [project_twice uw,← g.increment hw w' sub] at j
  linarith

theorem quotient_volume (hu : Full M U) (ht : Full M T) (ut : U ≤ T) (tv : T ≤ V) :
    vol M T = vol M U * vol (quotient M U V) (block U T) := by
  have := quotient_discrete hu V
  have p := (block_full ut tv ht).vol_pos
  refine le_antisymm ((Real.logb_le_logb (by norm_num : (1:ℝ) < 2) ht.vol_pos
      (mul_pos hu.vol_pos p)).mp ?_) ((Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
      (mul_pos hu.vol_pos p) ht.vol_pos).mp ?_)
  all_goals
    rw [Real.logb_mul hu.vol_pos.ne' p.ne']
    have c := quotient_cost hu ht ut tv
    unfold cost at c
    linarith


theorem lift_block (h : U ≤ T) : U ⊔ block U T = T := by
  apply le_antisymm (sup_le h inf_le_left)
  intro x hx
  exact mem_sup.mpr ⟨_,U.starProjection_apply_mem x,_,(mem_block h).mpr hx,add_sub_cancel _ _⟩

theorem block_lift {S : Submodule ℝ E} (s : S ≤ Uᗮ) : block U (U ⊔ S) = S := by
  apply le_antisymm _ (le_inf le_sup_right s)
  rintro x ⟨a,b⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp a
  have m : y ∈ Uᗮ := by simpa using (Uᗮ).sub_mem b (s hz)
  have e : y = 0 := (Submodule.disjoint_def.mp U.orthogonal_disjoint _ hy m)
  simpa [e]

theorem projected_le {S : Submodule ℝ E} (uv : U ≤ V) (hs : Full (quotient M U V) S) :
    S ≤ block U V := by
  refine hs.ge.trans (span_le.mpr ?_)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx.1
  exact (mem_block uv).mpr hz.2

theorem full_lift {S : Submodule ℝ E} (hu : Full M U) (hs : Full (quotient M U V) S) :
    Full M (U ⊔ S) := by
  let L := span ℝ (sect M (U ⊔ S) : Set E)
  have ul : U ≤ L := hu.ge.trans (span_mono fun x hx => ⟨hx.1,mem_sup_left hx.2⟩)
  refine le_antisymm sect_span_le (sup_le ul (hs.ge.trans (span_le.mpr ?_)))
  intro x hx
  obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx.1
  have zz : z ∈ U ⊔ S := (mem_block (le_sup_left : U ≤ U ⊔ S)).mp
    ⟨mem_sup_right hx.2, sub_starProjection_mem_orthogonal z⟩
  exact L.sub_mem (subset_span (show z ∈ (sect M (U ⊔ S) : Set E) from ⟨hz.1,zz⟩))
    (ul (U.starProjection_apply_mem z))

end Persistence
