import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Section geometry in an arbitrary finite dimensional real inner product space. -/
noncomputable section
namespace Persistence
open Module Submodule MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
set_option linter.unusedSectionVars false
variable {M N : Submodule ℤ E} {U V W : Submodule ℝ E}

def sect (M : Submodule ℤ E) (U : Submodule ℝ E) := M ⊓ U.restrictScalars ℤ
def Full (M : Submodule ℤ E) (U : Submodule ℝ E) : Prop :=
  span ℝ (sect M U : Set E) = U
def slice (M : Submodule ℤ E) (U : Submodule ℝ E) :=
  M.comap (U.subtype.restrictScalars ℤ)
local instance (S : Submodule ℝ E) : MeasureSpace S := measureSpaceOfInnerProductSpace

def vol (M : Submodule ℤ E) (U : Submodule ℝ E) : ℝ :=
  ZLattice.covolume (slice M U) MeasureTheory.volume
def cost (M : Submodule ℤ E) (U : Submodule ℝ E) : ℝ := Real.logb 2 (vol M U)
def proj (U : Submodule ℝ E) : E →ₗ[ℤ] E :=
  (LinearMap.id - U.starProjection.toLinearMap).restrictScalars ℤ

@[simp] theorem proj_apply (U : Submodule ℝ E) (x : E) :
    proj U x = x - U.starProjection x := rfl
@[simp] theorem proj_zero {x : E} : proj U x = 0 ↔ x ∈ U := by
  rw [proj_apply, sub_eq_zero, eq_comm, starProjection_eq_self_iff]

theorem discrete_sub {D : Submodule ℤ E} [DiscreteTopology M] (h : D ≤ M) :
    DiscreteTopology D := by
  exact DiscreteTopology.of_continuous_injective
    (f := inclusion h) (continuous_subtype_val.subtype_mk _) (inclusion_injective h)

instance sectDisc [DiscreteTopology M] : DiscreteTopology (sect M U) :=
  discrete_sub (M := M) inf_le_left

instance sliceDisc [DiscreteTopology M] : DiscreteTopology (slice M U) :=
  ZLattice.comap_discreteTopology ℝ M U.subtypeL.continuous U.injective_subtype

theorem sect_span_le : span ℝ (sect M U : Set E) ≤ U :=
  span_le.mpr fun _ h => h.2

theorem Full.lattice [DiscreteTopology M] (h : Full M U) : IsZLattice ℝ (slice M U) := by
  constructor
  apply eq_top_iff.mpr
  intro x _
  have hx : (x : E) ∈ span ℝ (sect M U : Set E) := h.ge x.property
  have he : sect M U = (slice M U).map (U.subtype.restrictScalars ℤ) := by
    ext y
    exact ⟨fun hy => ⟨⟨y,hy.2⟩,hy.1,rfl⟩, by rintro ⟨z,hz,rfl⟩; exact ⟨hz,z.2⟩⟩
  rw [he] at hx
  change (x : E) ∈ span ℝ (U.subtype '' (slice M U : Set U)) at hx
  rw [← map_span] at hx
  obtain ⟨y, hy, eq⟩ := hx
  exact U.injective_subtype eq ▸ hy

theorem Full.vol_pos [DiscreteTopology M] (h : Full M U) : 0 < vol M U := by
  let := h.lattice
  exact ZLattice.covolume_pos (slice M U) volume

theorem rkeq (D : Submodule ℤ E) [DiscreteTopology D] :
    finrank ℤ D = finrank ℝ (span ℝ (D : Set E)) := by
  have ht : DiscreteTopology (span ℤ (D : Set E)) := by rw [span_eq]; infer_instance
  have eq := Real.finrank_eq_int_finrank_of_discrete ht
  unfold Set.finrank at eq
  rw [span_eq] at eq
  exact eq.symm

theorem Full.rank [DiscreteTopology M] (h : Full M U) : finrank ℤ (sect M U) = finrank ℝ U :=
  (rkeq _).trans (congrArg (fun S : Submodule ℝ E => finrank ℝ S) h)

theorem Full.sup (h : Full M U) (k : Full M V) : Full M (U ⊔ V) := by
  apply le_antisymm sect_span_le
  exact sup_le (h.ge.trans (span_mono (fun x hx => ⟨hx.1, (le_sup_left : U ≤ U ⊔ V) hx.2⟩)))
    (k.ge.trans (span_mono (fun x hx => ⟨hx.1, (le_sup_right : V ≤ U ⊔ V) hx.2⟩)))

theorem Full.inf [DiscreteTopology M] (h : Full M U) (k : Full M V) : Full M (U ⊓ V) := by
  let A := sect M U
  let B := sect M V
  have ds : DiscreteTopology (A ⊔ B : Submodule ℤ E) :=
    discrete_sub (M := M) (sup_le inf_le_left inf_le_left)
  have di : A ⊓ B = sect M (U ⊓ V) := by
    ext x; exact ⟨fun y => ⟨y.1.1,y.1.2,y.2.2⟩,fun y => ⟨⟨y.1,y.2.1⟩,y.1,y.2.2⟩⟩
  have eq := A.rank_sup_add_rank_inf_eq B
  rw [di, ← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank,
      ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at eq
  have es : span ℝ ((A ⊔ B : Submodule ℤ E) : Set E) = U ⊔ V := by
    refine le_antisymm (span_le.mpr ?_) (sup_le ?_ ?_)
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
      exact mem_sup.mpr ⟨a,ha.2,b,hb.2,rfl⟩
    · exact h.ge.trans (span_mono (show (A : Set E) ⊆ ↑(A ⊔ B) from (le_sup_left : A ≤ A ⊔ B)))
    · exact k.ge.trans (span_mono (show (B : Set E) ⊆ ↑(A ⊔ B) from (le_sup_right : B ≤ A ⊔ B)))
  change _ + _ = finrank ℤ (sect M U) + finrank ℤ (sect M V) at eq
  rw [rkeq, es, rkeq, h.rank, k.rank, ← U.finrank_sup_add_finrank_inf_eq V] at eq
  exact eq_of_le_of_finrank_eq sect_span_le (Nat.add_left_cancel eq)


def project (M : Submodule ℤ E) (U V : Submodule ℝ E) :=
  (proj U).comp (sect M V).subtype

theorem proj_rank [DiscreteTopology M] (h : Full M U) (k : Full M V) (hu : U ≤ V) :
    finrank ℤ (project M U V).range + finrank ℝ U = finrank ℝ V := by
  let f := project M U V
  have eq : f.ker = (sect M U).comap (sect M V).subtype := by
    ext x
    change proj U x.val = 0 ↔ x.val ∈ sect M U
    rw [proj_zero]
    exact ⟨fun hx => ⟨x.2.1,hx⟩, fun hx => hx.2⟩
  have sub : sect M U ≤ sect M V := fun x hx => ⟨hx.1,hu hx.2⟩
  have ek : finrank ℤ f.ker = finrank ℝ U := by
    rw [eq, (comapSubtypeEquivOfLe sub).finrank_eq, h.rank]
  have r := f.rank_range_add_rank_ker
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank, ← Nat.cast_add, Nat.cast_inj,
    ek, k.rank] at r
  exact r


/-- Orthogonal projection in two stages agrees with direct projection. -/
theorem proj_comp (hu : U ≤ V) (x : E) : proj V (proj U x) = proj V x := by
  rw [proj_apply U, map_sub, proj_zero.mpr (hu (U.starProjection_apply_mem x)), sub_zero]

theorem proj_norm (hu : U ≤ V) (x : E) : ‖proj V x‖ ≤ ‖proj U x‖ := by
  rw [proj_apply, starProjection_minimal]
  exact ciInf_le ⟨0,fun _ ⟨_,e⟩ => e ▸ norm_nonneg _⟩
    (⟨U.starProjection x,hu (U.starProjection_apply_mem x)⟩ : V)

/-- An integral basis computes the squared Haar covolume of the actual section.
Compare the orthonormal-coordinate argument in Gu, SecSubmodAux2. -/
/- The determinant calculation adapts SpherePack.SecSubmodAux.covol_sq_eq_det_gram,
   revision fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e. See UPSTREAM-LICENSE.
   Here the basis lies in the ambient integer section and is transported to U. -/
theorem gram_vol [DiscreteTopology M] (h : Full M U) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (sect M U)) :
    vol M U ^ 2 = (Matrix.gram ℝ (fun i => (b i : E))).det := by
  let := h.lattice
  let e : slice M U ≃ₗ[ℤ] sect M U :=
    { toFun := fun x => ⟨x.val.val,x.2,x.val.2⟩
      invFun := fun x => ⟨⟨x.val,x.2.2⟩,x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a := b.map e.symm
  have hc : Fintype.card ι = finrank ℝ U := (finrank_eq_card_basis b).symm.trans h.rank
  let o := (stdOrthonormalBasis ℝ U).reindex (Fintype.equivFinOfCardEq hc).symm
  have ho : (volume : Measure U).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
    simp
  change vol M U ^ 2 = (Matrix.gram ℝ (fun i => (a i : U))).det
  rw [vol, ZLattice.covolume_eq_det_mul_measureReal _ volume a o.toBasis, ho, mul_one,
    sq_abs, Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul,
    Matrix.det_conjTranspose, Basis.det_apply]
  simp only [star_trivial, sq]
  congr 2

def Generates (M : Submodule ℤ E) (U V : Submodule ℝ E) (x : E) : Prop :=
  x ∈ sect M V ∧ x ∉ U ∧ ∀ y ∈ sect M V, ∃ n : ℤ, proj U y = n • proj U x

theorem generator [DiscreteTopology M] (h : Full M U) (k : Full M V)
    (hu : U ≤ V) (step : finrank ℝ V = finrank ℝ U + 1) :
    ∃ x, Generates M U V x := by
  let f := project M U V
  have rank : finrank ℤ f.range = 1 := by
    have := proj_rank h k hu
    change finrank ℤ f.range + _ = _ at this
    omega
  have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsAddTorsionFree E := .of_module_rat _
  have pr := (f.range.finrank_le_one_iff_isPrincipal).mp rank.le
  obtain ⟨z, hz⟩ := pr
  obtain ⟨x,hx⟩ := (show z ∈ f.range by rw [hz]; exact mem_span_singleton_self _)
  have nz : z ≠ 0 := by
    intro eq
    rw [hz, eq, span_zero_singleton, finrank_bot] at rank
    contradiction
  change proj U x.val = z at hx
  refine ⟨x,x.property,fun bad => nz (hx.symm.trans (proj_zero.mpr bad)),?_⟩
  intro y hy
  have mem : proj U y ∈ f.range := ⟨⟨y,hy⟩,rfl⟩
  rw [hz, mem_span_singleton] at mem
  obtain ⟨n,hn⟩ := mem
  exact ⟨n,by rw [hx,hn]⟩


theorem gram_step {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → E)
    (hv : span ℝ (Set.range v) = U) (x : E) :
    (Matrix.gram ℝ (Sum.elim v (fun _ : Unit => x))).det =
      (Matrix.gram ℝ v).det * ‖proj U x‖ ^ 2 := by
  classical
  have hm : U.starProjection x ∈ span ℝ (Set.range v) := hv.ge (U.starProjection_apply_mem x)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hm
  let w := Sum.elim v (fun _ : Unit => x)
  let A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ i => -c i) 1
  let B : Matrix ι Unit ℝ := Matrix.of fun i _ => ⟪v i,x⟫
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => ‖proj U x‖ ^ 2
  have dot (y : E) :
      ∑ i, -c i * ⟪v i, y⟫ + ⟪x,y⟫ = ⟪proj U x, y⟫ := by
    rw [proj_apply, inner_sub_left, ← hc, sum_inner]
    simp [real_inner_smul_left, sub_eq_add_neg, add_comm]
  have prod : A * Matrix.gram ℝ w = Matrix.fromBlocks (Matrix.gram ℝ v) B 0 D := by
    ext (i | i) (j | j)
    · simp [A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, w]
    · simp [A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, w, B]
    · have h : v j ∈ U := hv.le (subset_span (Set.mem_range_self _))
      have q : ⟪proj U x,v j⟫ = 0 := (mem_orthogonal' U _).mp
        (sub_starProjection_mem_orthogonal x) _ h
      simpa [A, Matrix.mul_apply, Fintype.sum_sum_type, w, Matrix.gram_apply] using
        (dot (v j)).trans q
    · have q : ⟪proj U x,x⟫ = ‖proj U x‖ ^ 2 := by
        have a : ⟪proj U x,U.starProjection x⟫ = 0 := (mem_orthogonal' U _).mp
          (sub_starProjection_mem_orthogonal x) _ (U.starProjection_apply_mem x)
        have b := real_inner_self_eq_norm_sq (proj U x)
        nth_rw 2 [proj_apply] at b
        rwa [inner_sub_right, a, sub_zero] at b
      simpa [A, Matrix.mul_apply, Fintype.sum_sum_type, w, Matrix.gram_apply, D] using
        (dot x).trans q
  have e := congrArg Matrix.det prod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique D] at e
  simpa [A, Matrix.det_fromBlocks_zero₁₂, w, D] using e


theorem span_basis (h : Full M U) {ι : Type} (b : Basis ι ℤ (sect M U)) :
    span ℝ (Set.range fun i => (b i : E)) = U := by
  have e : span ℤ (Set.range fun i => (b i : E)) = sect M U := by
    change span ℤ (Set.range ((sect M U).subtype ∘ b)) = _
    rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
  rw [← span_span_of_tower ℤ, e]
  exact h

theorem Generates.split {x : E} (g : Generates M U V x) (hu : U ≤ V) :
    ∃ e : (sect M U × ℤ) ≃ₗ[ℤ] sect M V, ∀ a n, (e (a,n) : E) = (a : E) + n • x := by
  have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsAddTorsionFree E := .of_module_rat _
  let f : (sect M U × ℤ) →ₗ[ℤ] sect M V :=
    { toFun := fun p => ⟨p.1.val + p.2 • x,(sect M V).add_mem
        ⟨p.1.2.1,hu p.1.2.2⟩ ((sect M V).smul_mem _ g.1)⟩
      map_add' := by intros; ext; simp [add_smul]; abel
      map_smul' := by intros; ext; simp [smul_add, mul_smul] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,n⟩ he
    have e : (a : E) + n • x = 0 := congrArg Subtype.val he
    have j := congrArg (proj U) e
    rw [map_add, proj_zero.mpr a.2.2, zero_add, map_smul, map_zero] at j
    have q := (smul_eq_zero.mp j).resolve_right (mt proj_zero.mp g.2.1)
    subst n
    simp only [zero_smul, add_zero] at e
    exact Prod.ext (Subtype.ext e) rfl
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨n,hn⟩ := g.2.2 _ y.property
    have mem : y.val - n • x ∈ sect M U :=
      ⟨M.sub_mem y.2.1 (M.smul_mem n g.1.1),proj_zero.mp (by rw [map_sub,map_smul,hn,sub_self])⟩
    exact ⟨(⟨_,mem⟩,n),Subtype.ext (sub_add_cancel _ _)⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun _ _ => rfl⟩


/-- Multiplicativity for a primitive rank-one extension. -/
theorem Generates.covolume [DiscreteTopology M] (h : Full M U) (k : Full M V)
    (hu : U ≤ V) {x : E} (g : Generates M U V x) :
    vol M V = vol M U * ‖proj U x‖ := by
  classical
  obtain ⟨e,he⟩ := g.split hu
  let b := Module.finBasis ℤ (sect M U)
  let c := (b.prod (Basis.singleton Unit ℤ)).map e
  have ec : (fun i => (c i : E)) = Sum.elim (fun i => (b i : E)) (fun _ : Unit => x) := by
    funext i
    rw [show (c i : E) = _ from he (b.prod (Basis.singleton Unit ℤ) i).1 (b.prod (Basis.singleton Unit ℤ) i).2]
    cases i <;> simp
  have eq := gram_vol k c
  rw [ec, gram_step _ (span_basis h b), ← gram_vol h, ← mul_pow] at eq
  exact (sq_eq_sq₀ k.vol_pos.le (mul_nonneg h.vol_pos.le (norm_nonneg _))).mp eq

theorem Generates.increment [DiscreteTopology M] (h : Full M U) (k : Full M V)
    (hu : U ≤ V) {x : E} (g : Generates M U V x) :
    cost M V - cost M U = Real.logb 2 ‖proj U x‖ := by
  have ne : proj U x ≠ 0 := mt proj_zero.mp g.2.1
  rw [cost, cost, g.covolume h k hu, Real.logb_mul h.vol_pos.ne' (norm_ne_zero_iff.mpr ne),
    add_sub_cancel_left]


theorem Generates.minimal {x y : E} (g : Generates M U V x) (hy : y ∈ sect M V)
    (yn : y ∉ U) : ‖proj U x‖ ≤ ‖proj U y‖ := by
  obtain ⟨n,hn⟩ := g.2.2 y hy
  have ne : n ≠ 0 := by
    intro en
    rw [en, zero_smul] at hn
    exact yn (proj_zero.mp hn)
  rw [hn, norm_zsmul ℝ, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs ne)

theorem Full.adjoin (h : Full M U) {x : E} (hx : x ∈ M) : Full M (U ⊔ ℝ ∙ x) := by
  refine h.sup (le_antisymm sect_span_le ?_)
  exact (span_singleton_le_iff_mem _ _).mpr (subset_span (show x ∈ sect M (ℝ ∙ x) from
    ⟨hx,mem_span_singleton_self _⟩))

theorem Full.induct_up (h : Full M U) (k : Full M V) (hu : U ≤ V)
    (P : Submodule ℝ E → Prop) (start : P U)
    (step : ∀ T, Full M T → U ≤ T → T ≤ V → P T →
      ∀ x ∈ sect M V, x ∉ T → P (T ⊔ ℝ ∙ x)) : P V := by
  suffices ∀ n : ℕ, ∀ T, Full M T → U ≤ T → T ≤ V → P T →
      finrank ℝ V ≤ finrank ℝ T + n → P V by
    exact this (finrank ℝ V) U h le_rfl hu start (by omega)
  intro n
  induction n with
  | zero =>
    intro T _ _ tv pt eq
    exact (eq_of_le_of_finrank_eq tv (le_antisymm (finrank_mono tv) (by omega))) ▸ pt
  | succ n ih =>
    intro T ht ut tv pt eq
    rcases tv.eq_or_lt with e|lt
    · exact e ▸ pt
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ sect M V, x ∉ T := by
      by_contra! contra
      exact lt.not_ge (k.ge.trans (span_le.mpr contra))
    exact ih _ (ht.adjoin hx.1) (ut.trans le_sup_left)
      (sup_le tv ((span_singleton_le_iff_mem _ _).mpr hx.2)) (step T ht ut tv pt x hx nx)
      (by rw [finrank_sup_span_singleton nx]; omega)


theorem step_bound [DiscreteTopology M] (h : Full M U) (k : Full M V)
    (hu : U ≤ V) (step : finrank ℝ V = finrank ℝ U + 1)
    {x : E} (hx : x ∈ sect M V) (nx : x ∉ U) :
    cost M V - cost M U ≤ Real.logb 2 ‖proj U x‖ := by
  obtain ⟨y,g⟩ := generator h k hu step
  rw [g.increment h k hu, Real.logb_le_logb (by norm_num)
    (norm_pos_iff.mpr (mt proj_zero.mp g.2.1)) (norm_pos_iff.mpr (mt proj_zero.mp nx))]
  exact g.minimal hx nx

/-- Diminishing increments along a saturated chain. This includes skew spans. -/
theorem submodular [DiscreteTopology M] (h : Full M U) (k : Full M V) :
    cost M (U ⊔ V) - cost M U ≤ cost M V - cost M (U ⊓ V) := by
  refine (h.inf k).induct_up k inf_le_right
    (fun T => cost M (U ⊔ T) - cost M U ≤ cost M T - cost M (U ⊓ V)) (by simp) ?_
  intro T ht ut tv ih x hx nx
  have ext : ∀ y ∈ T ⊔ ℝ ∙ x, y ∈ V :=
    sup_le tv ((span_singleton_le_iff_mem _ _).mpr hx.2)
  obtain ⟨y,g⟩ := generator ht (ht.adjoin hx.1) le_sup_left (finrank_sup_span_singleton nx)
  have hy : y ∉ U ⊔ T := by
    intro yy
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp yy
    have av : a ∈ V := by
      have aux := V.sub_mem (ext _ g.1.2) (tv hb)
      rwa [← e,add_sub_cancel_right] at aux
    exact g.2.1 (e ▸ T.add_mem (ut ⟨ha,av⟩) hb)
  have ex : (U ⊔ T) ⊔ ℝ ∙ x = (U ⊔ T) ⊔ ℝ ∙ y := by
    have e : T ⊔ ℝ ∙ y = T ⊔ ℝ ∙ x := eq_of_le_of_finrank_eq
      (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr g.1.2))
      (by rw [finrank_sup_span_singleton g.2.1, finrank_sup_span_singleton nx])
    rw [sup_assoc,sup_assoc,e]
  have gg := step_bound (h.sup ht) ((h.sup ht).adjoin g.1.1) le_sup_left
    (finrank_sup_span_singleton hy) (x := y) ⟨g.1.1,mem_sup_right (mem_span_singleton_self _)⟩ hy
  have ll := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (norm_pos_iff.mpr (mt proj_zero.mp hy)) (norm_pos_iff.mpr (mt proj_zero.mp g.2.1))).mpr
      (proj_norm le_sup_right y)
  rw [← ex, sup_assoc] at gg
  have e := g.increment ht (ht.adjoin hx.1) le_sup_left
  linarith


theorem Full.mono_mod {m : ℕ} (hm : 0 < m) (lower : ∀ x ∈ M, m • x ∈ N)
    (h : Full M U) : Full N U := by
  refine le_antisymm sect_span_le (h.ge.trans (span_le.mpr ?_))
  intro x hx
  have mem : (m : ℝ) • x ∈ sect N U := by
    rw [Nat.cast_smul_eq_nsmul]
    exact ⟨lower x hx.1, U.toAddSubgroup.nsmul_mem hx.2 m⟩
  exact (smul_mem_iff _ (by positivity : (m : ℝ) ≠ 0)).mp (subset_span mem)

theorem proj_smul (U : Submodule ℝ E) (t : ℝ) (x : E) :
    proj U (t • x) = t • proj U x := by simp [smul_sub]

/-- Comparison solely from lifts in a real metric quotient, without a volume bound premise. -/
theorem compare [DiscreteTopology M] [DiscreteTopology N]
    (h : Full M U) (k : Full M V) (hu : U ≤ V)
    (same : ∀ T, Full M T → Full N T) {c : ℝ} (hc : 0 < c)
    (lift : ∀ x ∈ sect M V, ∃ y ∈ N, proj U y = c • proj U x) :
    cost N V - cost N U ≤ cost M V - cost M U +
      Real.logb 2 c * ((finrank ℝ V : ℝ) - finrank ℝ U) := by
  refine h.induct_up k hu (fun T => cost N T - cost N U ≤ cost M T - cost M U +
    Real.logb 2 c * ((finrank ℝ T : ℝ) - finrank ℝ U)) (by simp) ?_
  intro T ht ut tv ih x hx nx
  let W := T ⊔ ℝ ∙ x
  have hw : Full M W := ht.adjoin hx.1
  have wv : W ≤ V := sup_le tv ((span_singleton_le_iff_mem _ _).mpr hx.2)
  have tw : T ≤ W := le_sup_left
  have rank : finrank ℝ W = finrank ℝ T + 1 := finrank_sup_span_singleton nx
  obtain ⟨z,g⟩ := generator ht hw tw rank
  obtain ⟨y,hy,eq⟩ := lift z ⟨g.1.1,wv g.1.2⟩
  have yy : y - c • z ∈ U := proj_zero.mp (by rw [map_sub, proj_smul, eq, sub_self])
  have yw : y ∈ W := by
    simpa using W.add_mem (tw (ut yy)) (W.smul_mem c g.1.2)
  have py : proj T y = c • proj T z := by
    have a := proj_zero.mpr (ut yy)
    rw [map_sub,proj_smul,sub_eq_zero] at a
    exact a
  have nz : proj T z ≠ 0 := mt proj_zero.mp g.2.1
  have ny : y ∉ T := by
    intro hy'
    exact (smul_ne_zero hc.ne' nz) (py.symm.trans (proj_zero.mpr hy'))
  have b := step_bound (same T ht) (same W hw) tw rank (x := y) ⟨hy,yw⟩ ny
  rw [py, norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.logb_mul hc.ne'
    (norm_ne_zero_iff.mpr nz), ← g.increment ht hw tw] at b
  change cost N W - _ ≤ cost M W - _ + Real.logb 2 c * ((finrank ℝ W : ℝ) - _)
  rw [rank, Nat.cast_add, Nat.cast_one]
  linarith

end Persistence
