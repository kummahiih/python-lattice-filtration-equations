import Persistence.FirstLossRadius
import Persistence.ShortReduction
import Persistence.SharpTriple
import Persistence.WallDecrease

/-!
CCXXX §9. Support of a section missing a short frame.
The three-section inequality gives a quantitative lower bound on
the active rank. This avoids a separate limiting argument at bounded
rank. We also identify the projected rank and the effect of deleting
one active index.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation Filter
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {U : Submodule ℝ E} {δ : ℝ} {ι : Type}

/-- An index is active if deleting it loses the containment of the
section. For a basis this selects exactly its nonzero coordinates on U. -/
def active (w : ι → E) (U : Submodule ℝ E) : Set ι :=
  {i | ¬ U ≤ span ℝ (w '' ({i} : Set ι)ᶜ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem active_spans (b : Basis ι ℝ E) (U : Submodule ℝ E) :
    U ≤ span ℝ (b '' active b U) := by
  intro x hx
  apply b.mem_span_image.mpr
  intro i hi le
  exact (b.mem_span_image.mp (le hx) hi) rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem join_lines (w : ι → E) (J : Set ι) :
    join (fun i => ℝ ∙ w i) J = span ℝ (w '' J) := by
  apply le_antisymm
  · exact iSup₂_le fun i hi => (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i,hi,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact le_join (fun j => ℝ ∙ w j) hi (mem_span_singleton_self _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem split_support (w : ι → E) {J : Set ι} {i : ι} (hi : i ∈ J) :
    span ℝ (w '' J) = span ℝ (w '' (J \ {i})) ⊔ ℝ ∙ w i := by
  have eq : insert i (J \ {i}) = J := by ext j; simp; grind
  conv_lhs => rw [← eq,Set.image_insert_eq,span_insert,sup_comm]

variable [DiscreteTopology M]

/-- The factor 1/2 on the intersection in the triple penalty is
combined with the relative cost estimate for the partial sum. -/
private theorem rank_penalty {B : Submodule ℝ E} {x : E}
    (h : Normalized M) (hu : Full M U) (low : cost M U ≤ δ * dim U)
    (pos : 0 ≤ δ) (miss : x ∉ U) (line : Minimal M δ (ℝ ∙ x))
    (hb : Full M B) (rel : ∀ I, Full M I → I ≤ B →
      cost M B - cost M I ≤ δ * (dim B - dim I))
    (sub : U ≤ B ⊔ ℝ ∙ x) (need : ¬U ≤ B) :
    3 * cTwo ≤ δ * (dim (B ⊔ ℝ ∙ x) + (dim U + 1) / 2) := by
  have nz : x ≠ 0 := by rintro rfl; exact miss U.zero_mem
  have out : x ∉ B := fun hx => need (sub.trans
    (sup_le le_rfl ((span_singleton_le_iff_mem _ _).mpr hx)))
  have diff : U ⊓ (B ⊔ ℝ ∙ x) ≠ U ⊓ B ⊔ U ⊓ (ℝ ∙ x) := by
    rw [inf_eq_left.mpr sub,((disjoint_span_singleton' nz).mpr miss).eq_bot,sup_bot_eq]
    exact fun eq => need (eq.le.trans inf_le_right)
  have pay := (triple_penalty h hu hb line.1 diff).1
  have inc := rel _ (hu.inf hb) inf_le_right
  have base := rel ⊥ full_bot bot_le
  have single := line.2.2.1
  simp only [dim,finrank_bot,Nat.cast_zero,sub_zero,cost_bot] at base
  simp only [dim,finrank_span_singleton nz,Nat.cast_one,mul_one] at single
  have rr : dim (U ⊔ B) + dim (U ⊓ B) = dim U + dim B := by
    unfold dim
    exact_mod_cast U.finrank_sup_add_finrank_inf_eq B
  have rk : dim (B ⊔ ℝ ∙ x) = dim B + 1 := by
    rw [dim,finrank_sup_span_singleton out,Nat.cast_add,Nat.cast_one,dim]
  have sub' := dim_mono (sup_le sub le_sup_left : U ⊔ B ≤ B ⊔ ℝ ∙ x)
  change cost M B ≤ δ * dim B at base
  have budget : dim U + dim B + 1 - dim (U ⊓ B)/2 ≤ dim (B ⊔ ℝ ∙ x) + (dim U + 1)/2 := by
    linarith only [rr,rk,sub']
  linarith only [pay,inc,base,single,low,mul_le_mul_of_nonneg_left budget pos]

/-- Any collection of short nonzero lattice vectors spanning a space
containing U pays this rank-sensitive penalty if U misses all their
lines. Neither primitivity nor independence of the list is needed. -/
theorem support_penalty {w : ι → E} {J : Set ι} (h : Normalized M)
    (hu : Full M U) (nz : ⊥ < U) (low : cost M U ≤ δ * dim U)
    (mem : ∀ i, w i ∈ M) (short : ∀ i, ‖w i‖ ≤ 2 ^ δ) (miss : ∀ i, w i ∉ U)
    (sub : U ≤ span ℝ (w '' J)) :
    3 * cTwo ≤ δ * (dim (span ℝ (w '' J)) + (dim U + 1) / 2) ∧
    2 * cTwo ≤ δ * dim (span ℝ (w '' J)) := by
  have pos : 0 ≤ δ := by
    have d := dim_strict nz
    simp only [dim,finrank_bot,Nat.cast_zero] at d
    exact nonneg_of_mul_nonneg_left ((h.nonneg hu).trans low) d
  have line (i : ι) : Minimal M δ (ℝ ∙ w i) :=
    ShortLines.short_minimal (mem i) (fun e => miss i (e ▸ U.zero_mem)) (short i)
  obtain ⟨K,fK,inc,eq⟩ := finite_join (fun i => ℝ ∙ w i) J
  rw [join_lines,join_lines] at eq
  let D := {I : Set ι | I ⊆ K ∧ U ≤ span ℝ (w '' I)}
  have fin : D.Finite := fK.powerset.subset (fun _ hx => hx.1)
  obtain ⟨I,⟨ik,ui⟩,minimal⟩ := fin.exists_minimal ⟨K,Set.Subset.rfl,by rw [eq]; exact sub⟩
  have ne : I.Nonempty := by
    by_contra! empty
    rw [empty,Set.image_empty,span_empty] at ui
    exact nz.not_ge ui
  obtain ⟨i,hi⟩ := ne
  have need : ¬ U ≤ span ℝ (w '' (I \ {i})) := by
    intro smaller
    have he : I ⊆ I \ {i} := minimal ⟨Set.sdiff_subset.trans ik,smaller⟩ Set.sdiff_subset
    exact (he hi).2 rfl
  have rest := minimal_join line (I \ {i})
  rw [join_lines] at rest
  have step := split_support w hi
  rw [step] at ui
  have pay := rank_penalty h hu low pos (miss i) (line i) rest.1 rest.2 ui need
  rw [← step] at pay
  have ij := ik.trans inc
  have ds := dim_mono (span_mono (Set.image_mono ij) :
    span ℝ (w '' I) ≤ span ℝ (w '' J))
  have bound := pay.trans (mul_le_mul_of_nonneg_left
    (add_le_add ds (le_refl ((dim U + 1)/2))) pos)
  have strict : U < span ℝ (w '' J) :=
    lt_of_le_not_ge sub (fun back => miss i (back (subset_span ⟨i,ij hi,rfl⟩)))
  have gap : dim U + 1 ≤ dim (span ℝ (w '' J)) := by
    unfold dim
    exact_mod_cast Nat.succ_le_of_lt (finrank_lt_finrank_of_lt strict)
  exact ⟨bound,by linarith only [bound,mul_le_mul_of_nonneg_left gap pos]⟩

variable {m n : ℕ} {v : Fin m → M}

/-- The support in the displayed frame, before passing to the quotient. -/
abbrev support (v : Fin m → M) (U : Submodule ℝ E) :=
  active (fun i => (v i : E)) U

abbrev frameSpan (v : Fin m → M) (J : Set (Fin m)) :=
  span ℝ ((fun i => (v i : E)) '' J)

omit [DiscreteTopology M] in
theorem Config.support_spans (c : Config n v U δ) : U ≤ frameSpan v (support v U) := by
  let w := fun i => (v i : E)
  have top : span ℝ (Set.range w) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_span_eq_card c.independent,Fintype.card_fin,c.rank])
  simpa only [Basis.coe_mk] using active_spans (Basis.mk c.independent top.ge) U

omit [DiscreteTopology M] in
theorem Config.frame_rank (c : Config n v U δ) (J : Set (Fin m)) :
    finrank ℝ (frameSpan v J) = J.ncard := by
  classical
  rw [frameSpan,Set.image_eq_range,← Set.fintypeCard_eq_ncard]
  exact finrank_span_eq_card (c.independent.comp _ Subtype.val_injective)

omit [DiscreteTopology M] in
theorem Config.support_rank (c : Config n v U δ) :
    finrank ℝ U < (support v U).ncard ∧ (support v U).ncard ≤ m := by
  have nonempty : (support v U).Nonempty := by
    by_contra! empty
    have le := c.support_spans
    rw [empty,frameSpan,Set.image_empty,span_empty] at le
    exact c.nonzero.not_ge le
  obtain ⟨i,hi⟩ := nonempty
  have lt : U < frameSpan v (support v U) := lt_of_le_not_ge c.support_spans
    (fun back => c.miss i (back (subset_span ⟨i,hi,rfl⟩)))
  rw [← c.frame_rank]
  exact ⟨finrank_lt_finrank_of_lt lt,(frameSpan v _).finrank_le.trans c.rank.le⟩

theorem Config.support_bound (c : Config n v U δ) :
    3 * cTwo ≤ δ * ((support v U).ncard + (dim U + 1) / 2) ∧
    2 * cTwo ≤ δ * (support v U).ncard := by
  have pay := support_penalty c.normal c.full c.nonzero c.price
    (fun i => (v i).property) c.length c.miss c.support_spans
  have rk := c.frame_rank (support v U)
  unfold frameSpan at rk
  simpa only [dim,rk] using pay

theorem Config.rank_bound (c : Config n v U δ) : 2 * cTwo ≤ δ * n :=
  c.support_bound.2.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast c.support_rank.2.trans c.upper) c.nonneg)

/-- In particular the geometric infimum is strictly positive in every
admissible rank, regardless of whether a minimizer has been chosen. -/
theorem rho_lower (hn : 1 < n) : 2 * cTwo / n ≤ rho n := by
  let : Fact (1 < n) := ⟨hn⟩
  let : Fact (0 ≤ Deformation.wall n) := ⟨(Deformation.wall_pos hn).le⟩
  refine le_csInf ⟨_,(wall_config hn le_rfl).mem⟩ ?_
  rintro δ ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩
  exact (div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hn : (0:ℝ) < n)).mpr c.rank_bound

theorem rho_two : rho 2 = cTwo := by
  have h := upper_bounds (by decide : 1 < 2) le_rfl
  have eq : circuitConstant 2 = cTwo := by norm_num [circuitConstant,cTwo]
  have low := rho_lower (by decide : 1 < 2)
  norm_num at low
  exact le_antisymm (h.2.2.trans_eq eq) (by linarith)

/-- The active support grows at least on the scale n / log n. -/
theorem Config.support_at_wall (c : Config n v U δ) (le : δ ≤ Deformation.threshold n) :
    4 * cTwo * n < (support v U).ncard * Real.logb 2 n := by
  have hn := c.lower.trans_le c.upper
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have pk : (0:ℝ) < (support v U).ncard := by exact_mod_cast Nat.zero_lt_of_lt c.support_rank.1
  have cost := c.support_bound.2.trans (mul_le_mul_of_nonneg_right le pk.le)
  linarith only [mul_le_mul_of_nonneg_left cost pn.le,
    mul_lt_mul_of_pos_left (Deformation.threshold_lt hn) pk]

theorem threshold_tendsto : Tendsto Deformation.threshold atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => Real.logb 2 n / (2 * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,add_zero] using
      ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 2 0 1 (by norm_num)).comp
        tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ lim
  · exact (eventually_gt_atTop 1).mono fun _ hn => (Deformation.threshold_pos hn).le
  filter_upwards [eventually_gt_atTop 1] with n hn
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  exact ((lt_div_iff₀' (by positivity)).mpr (Deformation.threshold_lt hn)).le

/-- The onset depends only on the requested lower bound for the
support, uniformly over the ambient space and all configurations. -/
theorem support_eventually (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {L : Submodule ℤ F} [DiscreteTopology L] {k : ℕ}
      {w : Fin k → L} {W : Submodule ℝ F} {a : ℝ},
      Config n w W a → a ≤ Deformation.threshold n → K < (support w W).ncard := by
  have lim : Tendsto (fun n => Deformation.threshold n * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using threshold_tendsto.mul_const (K:ℝ)
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 2 * cTwo by
    linarith [constants.1]))] with n hn
  intro F ag ip fd ms bs L d k w W a c le
  by_contra! h
  exact hn.not_ge (c.support_bound.2.trans (mul_le_mul le (by exact_mod_cast h)
    (by positivity) (c.nonneg.trans le)))

/-- The projections of just the active columns span the residual space. -/
abbrev projectedSpan (v : Fin m → M) (U : Submodule ℝ E) (J : Set (Fin m)) :=
  span ℝ ((fun i => proj U (v i)) '' J)

omit [DiscreteTopology M] in
theorem Config.projected_rank (c : Config n v U δ) :
    finrank ℝ (projectedSpan v U (support v U)) + finrank ℝ U = (support v U).ncard := by
  let S := frameSpan v (support v U)
  let P := LinearMap.id - U.starProjection.toLinearMap
  let f := P.comp S.subtype
  have image : f.range = projectedSpan v U (support v U) := by
    rw [show f = P.comp S.subtype from rfl,LinearMap.range_comp,range_subtype]
    unfold S frameSpan
    rw [map_span,Set.image_image]
    rfl
  have ker : f.ker = U.comap S.subtype := by
    ext x
    exact (LinearMap.mem_ker (f := f)).trans (proj_zero (U := U) (x := (x : E)))
  have eq := f.finrank_range_add_finrank_ker
  rw [image,ker,(comapSubtypeEquivOfLe c.support_spans).finrank_eq] at eq
  exact eq.trans (c.frame_rank _)

omit [DiscreteTopology M] in
/-- Each active projection is nonzero and belongs to the span of the
other active projections. Thus the active family has no indispensable
vectors, even when some projections are parallel. -/
theorem Config.dispensable (c : Config n v U δ) {i : Fin m} (hi : i ∈ support v U) :
    proj U (v i) ≠ 0 ∧ proj U (v i) ∈ projectedSpan v U (support v U \ {i}) := by
  let J := support v U \ {i}
  let B := frameSpan v J
  have need : ¬ U ≤ B := by
    intro le
    exact hi (le.trans (span_mono (Set.image_mono (fun _ hj => hj.2))))
  have sub : U ≤ B ⊔ ℝ ∙ (v i : E) := by
    have le := c.support_spans
    rw [frameSpan,split_support _ hi] at le
    exact le
  have out := c.independent.notMem_span_image (s := J) (x := i) (fun hi' => hi'.2 rfl)
  have incl : U ⊔ B ≤ B ⊔ ℝ ∙ (v i : E) := sup_le sub le_sup_left
  have full : U ⊔ B = B ⊔ ℝ ∙ (v i : E) := by
    have lt : B < U ⊔ B := lt_of_le_not_ge le_sup_right (fun le => need (le_sup_left.trans le))
    apply eq_of_le_of_finrank_eq incl (le_antisymm (finrank_mono incl) ?_)
    rw [finrank_sup_span_singleton (show (v i : E) ∉ B from out)]
    exact Nat.succ_le_of_lt (finrank_lt_finrank_of_lt lt)
  have mem : (v i : E) ∈ U ⊔ B := full.ge (mem_sup_right (mem_span_singleton_self _))
  obtain ⟨x,hx,y,hy,eq⟩ := mem_sup.mp mem
  refine ⟨mt proj_zero.mp (c.miss i),?_⟩
  let P := LinearMap.id - U.starProjection.toLinearMap
  have image : B.map P = projectedSpan v U J := by
    unfold B frameSpan
    rw [map_span,Set.image_image]
    rfl
  rw [← image]
  exact ⟨y,hy,by change proj U y = proj U (v i); rw [← eq,map_add,proj_zero.mpr hx,zero_add]⟩

/-- The sharp hyperplane inequality applies inside the active span
even if there are additional inactive coordinates in the grade. -/
theorem Config.support_hyperplane (c : Config n v U δ)
    (codim : finrank ℝ U + 1 = (support v U).ncard) :
    Deformation.threshold (support v U).ncard ≤ δ := by
  classical
  let J := support v U
  let w := fun i : J => (v i : E)
  have size : Fintype.card J = (support v U).ncard := Set.fintypeCard_eq_ncard J
  have pos := finrank_lt_finrank_of_lt c.nonzero
  rw [finrank_bot] at pos
  have hyp : Hyperplane M w U (2 ^ δ) := by
    refine ⟨by omega,fun i => (v i).property,c.independent.comp _ Subtype.val_injective,
      fun i => c.length i,c.full,?_,codim.trans size.symm,fun i => c.miss i,?_⟩
    · have le := c.support_spans
      rw [frameSpan,Set.image_eq_range] at le
      exact le
    rw [size,← codim,Nat.add_sub_cancel,
      ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) c.full.vol_pos (by positivity),
      Real.logb_pow,Real.logb_rpow (by norm_num) (by norm_num),mul_comm]
    exact c.price
  simpa only [size,Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num)]
    using (hyp.sharp c.normal).1

/-- At a strict record for the scalar wall, projected rank one forces
all coordinates to be active and the full signed equality configuration.
The remaining geometric question is exclusion of projected rank ≥ 2. -/
theorem Config.rigidity_of_rank_one (c : Config n v U δ)
    (record : ∀ j, 2 ≤ j → j < n → Deformation.threshold n < Deformation.threshold j)
    (le : δ ≤ Deformation.threshold n)
    (one : finrank ℝ (projectedSpan v U (support v U)) = 1) :
    (support v U).ncard = n ∧ m = n ∧ δ = Deformation.threshold n ∧
      WallConfiguration M (fun i => (v i : E)) U := by
  have codim := c.projected_rank
  rw [one,add_comm] at codim
  have bound := c.support_hyperplane codim
  have pos := finrank_lt_finrank_of_lt c.nonzero
  rw [finrank_bot] at pos
  have tot := c.support_rank.2
  have size : (support v U).ncard = n := by
    refine le_antisymm (tot.trans c.upper) (le_of_not_gt fun lt => ?_)
    exact (record _ (by omega) lt).not_ge (bound.trans le)
  rw [size] at bound
  have eq := le.antisymm bound
  have mn := le_antisymm c.upper (size ▸ tot)
  refine ⟨size,mn,eq,(c.hyperplane (by omega)).2 ?_⟩
  rw [mn,eq]

/-- For n in the proved range of scalar records, all counterexamples
to the rigidity conclusion must have projected rank at least two. -/
theorem Config.projected_dichotomy (c : Config n v U δ) (hn : 67108864 ≤ n)
    (le : δ ≤ Deformation.threshold n) :
    2 ≤ finrank ℝ (projectedSpan v U (support v U)) ∨
      ((support v U).ncard = n ∧ m = n ∧ δ = Deformation.threshold n ∧
        WallConfiguration M (fun i => (v i : E)) U) := by
  by_cases large : 2 ≤ finrank ℝ (projectedSpan v U (support v U))
  · exact Or.inl large
  have pos := c.support_rank.1
  have rank := c.projected_rank
  exact Or.inr (c.rigidity_of_rank_one (fun _ hk lt => Deformation.threshold_record hn hk lt)
    le (by omega))

end Persistence.FirstLoss
