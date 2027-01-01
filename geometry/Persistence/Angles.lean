import Persistence.Finiteness
import Persistence.Saturation

/-!
CCXXIX Lemma 8.2. Bound the contraction of each lattice direction directly
via a rank-one section. This avoids diagonalizing a matrix of principal
angles. A three-term relation modulo the pair intersections is impossible
when the three section costs have sufficiently small sum.
-/

noncomputable section
namespace Persistence.Adaptation
open Submodule Module
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U V D A B C : Submodule ℝ E}

/-- The drop in length of a projected direction accounts for at most
the total volume defect. The vector need not be primitive. -/
theorem defect_projection (hu : Full M U) (hv : Full M V)
    {x : E} (hx : x ∈ sect M V) (nx : x ∉ U) :
    Real.logb 2 ‖proj (U ⊓ V) x‖ - Real.logb 2 ‖proj U x‖ ≤
      cost M U + cost M V - cost M (U ⊓ V) - cost M (U ⊔ V) := by
  let I := U ⊓ V
  let X := I ⊔ ℝ ∙ x
  have xi : x ∉ I := fun h => nx h.1
  have ix : I ≤ X := le_sup_left
  have xv : X ≤ V := sup_le inf_le_right ((span_singleton_le_iff_mem _ _).mpr hx.2)
  have hi := hu.inf hv
  have hX : Full M X := hi.adjoin hx.1
  have rank : finrank ℝ X = finrank ℝ I + 1 := finrank_sup_span_singleton xi
  obtain ⟨y,g⟩ := generator hi hX ix rank
  have ny : y ∉ U := fun h => g.2.1 ⟨h, xv g.1.2⟩
  have eq : I ⊔ ℝ ∙ y = X := eq_of_le_of_finrank_eq
    (sup_le ix ((span_singleton_le_iff_mem _ _).mpr g.1.2))
    (by rw [rank, finrank_sup_span_singleton g.2.1])
  have e := g.increment hi hX ix
  have b := step_bound hu (hu.adjoin g.1.1) le_sup_left (finrank_sup_span_singleton ny)
    (x := y) ⟨g.1.1,mem_sup_right (mem_span_singleton_self _)⟩ ny
  have uy : U ⊔ ℝ ∙ y = U ⊔ X := by
    rw [← eq, ← sup_assoc, sup_eq_left.mpr (show I ≤ U from inf_le_left)]
  rw [uy] at b
  have s := submodular (hX.sup hu) hv
  rw [sup_inf_assoc_of_le U xv, sup_eq_left.mpr ix, sup_assoc,
    sup_eq_right.mpr (xv.trans le_sup_right), sup_comm X U] at s
  obtain ⟨n,hn⟩ := g.2.2 x ⟨hx.1,mem_sup_right (mem_span_singleton_self _)⟩
  have hn' := congrArg (proj U) hn
  rw [proj_comp inf_le_left, map_smul, proj_comp inf_le_left] at hn'
  have nz : ‖(n : ℝ)‖ ≠ 0 := by
    intro h
    have ne : n = 0 := by exact_mod_cast norm_eq_zero.mp h
    rw [ne,zero_smul] at hn'
    exact nx (proj_zero.mp hn')
  rw [hn,hn', norm_zsmul ℝ, norm_zsmul ℝ,
      Real.logb_mul nz (norm_ne_zero_iff.mpr (mt proj_zero.mp g.2.1)),
      Real.logb_mul nz (norm_ne_zero_iff.mpr (mt proj_zero.mp ny))]
  linarith

theorem projection_separated (hu : Full M U) (hv : Full M V)
    (small : cost M U + cost M V - cost M (U ⊓ V) - cost M (U ⊔ V) ≤ 1/6)
    {x : E} (hx : x ∈ sect M V) (nx : x ∉ U) :
    3 * ‖proj (U ⊓ V) x‖ ^ 2 < 4 * ‖proj U x‖ ^ 2 := by
  have b := (defect_projection hu hv hx nx).trans small
  have p : 0 < ‖proj U x‖ := norm_pos_iff.mpr (mt proj_zero.mp nx)
  have q : 0 < ‖proj (U ⊓ V) x‖ := norm_pos_iff.mpr (mt proj_zero.mp (show x ∉ U ⊓ V from fun h => nx h.1))
  have g : 1 < Real.logb 2 (((4:ℝ)/3) ^ 3) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
      Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by positivity)]
    norm_num
  rw [Real.logb_pow] at g
  norm_num at g
  have e : ‖proj (U ⊓ V) x‖ ^ 2 < (4/3) * ‖proj U x‖ ^ 2 := by
    rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  linarith

/-- Testing against half the other vector gives the quadratic form
needed to rule out cancellation. No normalization of vectors is needed. -/
theorem pair_positive (h : Normalized M) (hu : Full M U) (hv : Full M V)
    (small : cost M U + cost M V ≤ 1/6) (meet : U ⊓ V = D)
    {x y : E} (hx : x ∈ sect M V) (nx : x ∉ D) (hy : y ∈ U) :
    0 < ‖proj D x‖ ^ 2 + 4 * ⟪proj D x, proj D y⟫ + ‖proj D y‖ ^ 2 := by
  subst D
  have b := projection_separated hu hv
    (by linarith [h.nonneg (hu.inf hv), h.nonneg (hu.sup hv)]) hx (fun bad => nx ⟨bad,hx.2⟩)
  have e := proj_len U (proj (U ⊓ V) x + (1/2:ℝ) • proj (U ⊓ V) y)
  rw [map_add, proj_comp inf_le_left, proj_smul, proj_comp inf_le_left, proj_zero.mpr hy,
      smul_zero, add_zero] at e
  have e' := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at e'
  linarith

theorem no_triangle (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (ab : cost M A + cost M B ≤ 1/6) (bc : cost M B + cost M C ≤ 1/6)
    (ca : cost M C + cost M A ≤ 1/6)
    (eab : A ⊓ B = D) (ebc : B ⊓ C = D) (eca : C ⊓ A = D)
    {x y z : E} (hx : x ∈ sect M A) (hy : y ∈ sect M B) (hz : z ∈ sect M C)
    (rel : x + y + z = 0) : x ∈ D := by
  by_contra nx
  have ny : y ∉ D := by
    intro hy'
    have m : x ∈ C := by
      have n := C.sub_mem (C.neg_mem hz.2) ((show D ≤ C from ebc ▸ inf_le_right) hy')
      rw [← eq_neg_of_add_eq_zero_left rel, add_sub_cancel_right] at n
      exact n
    exact nx (eca ▸ show x ∈ C ⊓ A from ⟨m,hx.2⟩)
  have p := pair_positive h hb ha (by linarith) ((inf_comm _ _).trans eab) hx nx hy.2
  have q := pair_positive h hc hb (by linarith) ((inf_comm _ _).trans ebc) hy ny hz.2
  have r := pair_positive h hc ha ca eca hx nx hz.2
  have eq := congrArg (proj D) rel
  rw [map_add,map_add,map_zero] at eq
  have a := congrArg (fun w : E => ‖w‖ ^ 2) eq
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_zero] at a
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem enlarged_meet (A B C : Submodule ℝ E) :
    (A ⊔ B ⊓ C) ⊓ (B ⊔ C ⊓ A) = B ⊓ C ⊔ (A ⊓ B ⊔ A ⊓ C) := by
  rw [← inf_sup_assoc_of_le B (show C ⊓ A ≤ A ⊔ B ⊓ C from inf_le_right.trans le_sup_left),
    sup_comm A _, sup_inf_assoc_of_le A (show B ⊓ C ≤ B from inf_le_left),
    sup_assoc, inf_comm C A]

theorem enlarged_bound (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C) :
    cost M (A ⊔ B ⊓ C) ≤ cost M A + cost M B + cost M C := by
  linarith [submodular ha (hb.inf hc), submodular hb hc, h.nonneg (ha.inf (hb.inf hc)),
    h.nonneg (hb.sup hc)]

/-- A sufficient (non-sharp) bound for the distributive identity. -/
theorem cheap_triple (h : Normalized M) (ha : Full M A) (hb : Full M B) (hc : Full M C)
    (small : cost M A + cost M B + cost M C ≤ 1/12) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  refine le_antisymm ((ha.inf (hb.sup hc)).ge.trans (span_le.mpr ?_))
    (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right))
  intro x hx
  have ex := exact_join hb hc (by
    linarith [h.nonneg ha, h.nonneg (hb.inf hc), h.nonneg (hb.sup hc)])
  have px : (⟨x,hx.1⟩ : M) ∈ inside M (B ⊔ C) := hx.2.2
  rw [ex] at px
  obtain ⟨y,hy,z,hz,e⟩ := mem_sup.mp px
  have ey : y.val + z.val = x := congrArg Subtype.val e
  let D := B ⊓ C ⊔ (A ⊓ B ⊔ A ⊓ C)
  have eb : (B ⊔ C ⊓ A) ⊓ (C ⊔ A ⊓ B) = D := by
    rw [enlarged_meet, inf_comm C A, inf_comm B A]
    unfold D
    ac_rfl
  have ec : (C ⊔ A ⊓ B) ⊓ (A ⊔ B ⊓ C) = D := by
    rw [enlarged_meet, inf_comm C A, inf_comm C B]
    unfold D
    rw [← sup_assoc, sup_comm _ (B ⊓ C)]
  have ba := enlarged_bound h ha hb hc
  have bb := enlarged_bound h hb hc ha
  have bc := enlarged_bound h hc ha hb
  have xd : x ∈ D := no_triangle h (ha.sup (hb.inf hc)) (hb.sup (hc.inf ha)) (hc.sup (ha.inf hb))
    (by linarith) (by linarith) (by linarith) (enlarged_meet A B C) eb ec
    ⟨hx.1,mem_sup_left hx.2.1⟩ (y := -y.val) (z := -z.val)
    ⟨M.neg_mem y.2,mem_sup_left (B.neg_mem hy)⟩ ⟨M.neg_mem z.2,mem_sup_left (C.neg_mem hz)⟩
    (by rw [← ey]; abel)
  have xm : x ∈ A ⊓ D := ⟨hx.2.1,xd⟩
  unfold D at xm
  rw [← inf_sup_assoc_of_le (B ⊓ C) (show A ⊓ B ⊔ A ⊓ C ≤ A from
    sup_le inf_le_left inf_le_left)] at xm
  have inc : A ⊓ (B ⊓ C) ⊔ (A ⊓ B ⊔ A ⊓ C) ≤ A ⊓ B ⊔ A ⊓ C :=
    sup_le ((inf_le_inf le_rfl inf_le_left).trans le_sup_left) le_rfl
  exact inc xm

variable {ι : Type} [Finite ι] [IsZLattice ℝ M] {F : ι → Submodule ℝ E} {τ : ℝ}

/-- Only strict decreases in dimension need to be charged. -/
theorem trimmed_meet (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ) (C : Set ι) :
    Full M (meet F C) ∧ cost M (meet F C) + finrank ℝ (meet F C) * τ ≤ finrank ℝ E * τ := by
  induction C, Set.toFinite C using Set.Finite.induction_on with
  | empty =>
    rw [show meet F ∅ = ⊤ by simp [meet], finrank_top, h.unit, zero_add]
    exact ⟨full_top,le_rfl⟩
  | @insert i C hi _ ih =>
    rw [meet_insert]
    obtain ⟨hc,bc⟩ := ih
    refine ⟨hc.inf (full i), ?_⟩
    by_cases eq : meet F C ⊓ F i = meet F C
    · rwa [eq]
    have lt : finrank ℝ (meet F C ⊓ F i : Submodule ℝ E) + 1 ≤ finrank ℝ (meet F C) := by
      have m := finrank_mono (show meet F C ⊓ F i ≤ meet F C from inf_le_left)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne m (fun e => eq (eq_of_le_of_finrank_eq inf_le_left e)))
    have mul := mul_le_mul_of_nonneg_right
      (show (finrank ℝ (meet F C ⊓ F i : Submodule ℝ E) : ℝ) + 1 ≤ finrank ℝ (meet F C) by exact_mod_cast lt) pos
    linarith [cheap i, submodular hc (full i), h.nonneg (hc.sup (full i))]

omit [IsZLattice ℝ M] in
theorem trimmed_join (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ) (J : Set ι) :
    Full M (join F J) ∧ cost M (join F J) ≤ finrank ℝ (join F J) * τ := by
  induction J, Set.toFinite J using Set.Finite.induction_on with
  | empty =>
    rw [show join F ∅ = ⊥ by simp [join], finrank_bot, Nat.cast_zero, zero_mul, (bot_cost (M := M)).2]
    exact ⟨(bot_cost (M := M)).1,le_rfl⟩
  | @insert i J hi _ ih =>
    rw [show join F (insert i J) = F i ⊔ join F J by simp only [join, iSup_insert]]
    obtain ⟨hj,bj⟩ := ih
    refine ⟨(full i).sup hj, ?_⟩
    by_cases eq : F i ⊔ join F J = join F J
    · rwa [eq]
    have lt : finrank ℝ (join F J) + 1 ≤ finrank ℝ (F i ⊔ join F J : Submodule ℝ E) := by
      have m := finrank_mono (show join F J ≤ F i ⊔ join F J from le_sup_right)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne m (fun e => eq (eq_of_le_of_finrank_eq le_sup_right e).symm))
    have mul := mul_le_mul_of_nonneg_right
      (show (finrank ℝ (join F J) : ℝ) + 1 ≤ finrank ℝ (F i ⊔ join F J : Submodule ℝ E) by exact_mod_cast lt) pos
    linarith [cheap i, submodular (full i) hj, h.nonneg ((full i).inf hj)]

/-- The two budgets used to pass from triples to simultaneous integral
coordinates. The first controls the index of the integral sums, the
second tests the three actual subspaces occurring in each insertion. -/
structure FamilyBound (M : Submodule ℤ E) (τ : ℝ) : Prop where
  pos : 0 ≤ τ
  index : (3 * finrank ℝ E + 1) * τ < 1
  triple : ∀ {A B C : Submodule ℝ E}, Full M A → Full M B → Full M C →
    cost M A + cost M B + cost M C ≤ (2 * finrank ℝ E + 1) * τ →
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C

omit [IsZLattice ℝ M] in
theorem small_family_bound (h : Normalized M) (pos : 0 ≤ τ)
    (small : (2 * finrank ℝ E + 1) * τ ≤ 1/12) : FamilyBound M τ :=
  ⟨pos, by linarith, fun ha hb hc b => cheap_triple h ha hb hc (b.trans small)⟩

theorem FamilyBound.distribute_exact (bound : FamilyBound M τ)
    (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (C J : Set ι) :
    meet F C ⊓ join F J = join (fun i => meet F C ⊓ F i) J ∧
    inside M (meet F C ⊓ join F J) = join (fun i => inside M (meet F C ⊓ F i)) J := by
  have pos := bound.pos
  have cap := bound.index
  obtain ⟨hc,bc⟩ := trimmed_meet h full cheap pos C
  have b : cost M (meet F C) ≤ finrank ℝ E * τ :=
    le_trans (le_add_of_nonneg_right (by positivity)) bc
  induction J, Set.toFinite J using Set.Finite.induction_on with
  | empty =>
    have zero : inside M ⊥ = ⊥ := by ext; simp [inside]
    simp [join,zero]
  | @insert i J hi _ ih =>
    obtain ⟨hj,bj⟩ := trimmed_join h full cheap pos J
    have d : cost M (join F J) ≤ finrank ℝ E * τ := bj.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (join F J).finrank_le) pos)
    have triple := bound.triple hc (full i) hj (by linarith [cheap i])
    have add := exact_join (hc.inf (full i)) (hc.inf hj) (by
      linarith [cheap i, submodular hc (full i), submodular hc hj,
        h.nonneg (hc.sup (full i)), h.nonneg (hc.sup hj),
        h.nonneg ((hc.inf (full i)).inf (hc.inf hj)), h.nonneg ((hc.inf (full i)).sup (hc.inf hj))])
    rw [show join F (insert i J) = F i ⊔ join F J by simp only [join, iSup_insert], triple]
    constructor
    · rw [ih.1]
      simp only [join, iSup_insert]
    · rw [add,ih.2]
      simp only [join, iSup_insert]

theorem distribute_exact (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ)
    (small : (2 * finrank ℝ E + 1) * τ ≤ 1/12) (C J : Set ι) :
    meet F C ⊓ join F J = join (fun i => meet F C ⊓ F i) J ∧
    inside M (meet F C ⊓ join F J) = join (fun i => inside M (meet F C ⊓ F i)) J :=
  (small_family_bound h pos small).distribute_exact h full cheap C J

theorem FamilyBound.adapted_small (bound : FamilyBound M τ)
    (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) :
    Adapted (fun i => inside M (F i)) := by
  have dist := bound.distribute_exact h full cheap
  refine (lattice_iff M F (fun i => rational_iff.mpr (full i))).mpr
    ⟨fun C J _ => (dist C J).1, ?_⟩
  intro C
  rw [← (dist C Cᶜ).1, (dist C Cᶜ).2]
  unfold overlap
  rw [← inside_meet]
  rfl

theorem adapted_small (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ)
    (small : (2 * finrank ℝ E + 1) * τ ≤ 1/12) :
    Adapted (fun i => inside M (F i)) :=
  (small_family_bound h pos small).adapted_small h full cheap

/-- The basis works for all rational sections under the cutoff, with
no enumeration or finiteness hypothesis on the family. -/
theorem FamilyBound.simultaneous (bound : FamilyBound M τ)
    (h : Normalized M) :
    ∃ (κ : Type) (b : Basis κ ℤ M), ∀ U, Full M U → cost M U ≤ τ →
      ∃ S : Set κ, inside M U = span ℤ (b '' S) ∧ U = span ℝ (b.ofZLatticeBasis ℝ M '' S) := by
  let T := {U : Submodule ℝ E | Full M U ∧ cost M U ≤ τ}
  have fin : T.Finite := by
    refine (finite_sections (M := M) (2 ^ τ)).subset ?_
    intro U hu
    refine ⟨hu.1, ?_⟩
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hu.1.vol_pos (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
    exact hu.2
  let : Finite T := fin
  obtain ⟨κ,b,S,coord⟩ := bound.adapted_small h (F := fun u : T => u.val)
    (fun u => u.property.1) (fun u => u.property.2)
  refine ⟨κ,b,?_⟩
  intro U hu cheap
  let u : T := ⟨U,hu,cheap⟩
  have eq : inside M U = span ℤ (b '' S u) := coord u
  refine ⟨S u,eq,?_⟩
  calc
    U = span ℝ ((inside M U).map M.subtype : Set E) := (rational_iff.mpr hu).symm
    _ = _ := by
      rw [eq, map_span, span_span_of_tower, Set.image_image]
      congr 2
      exact funext fun j => (b.ofZLatticeBasis_apply ℝ M j).symm

theorem simultaneous (h : Normalized M) (pos : 0 ≤ τ)
    (small : (2 * finrank ℝ E + 1) * τ ≤ 1/12) :
    ∃ (κ : Type) (b : Basis κ ℤ M), ∀ U, Full M U → cost M U ≤ τ →
      ∃ S : Set κ, inside M U = span ℤ (b '' S) ∧ U = span ℝ (b.ofZLatticeBasis ℝ M '' S) :=
  (small_family_bound h pos small).simultaneous h

/-- CCXXIX Lemma 8.2, at the chapter's stated threshold. -/
theorem nearly_minimal (h : Normalized M) (n₀ : ℕ) (size : finrank ℝ E ≤ n₀) :
    ∃ (κ : Type) (b : Basis κ ℤ M), ∀ U, Full M U →
      cost M U ≤ finrank ℝ E * (1 / (100 * (n₀ : ℝ) ^ 3)) →
      ∃ S : Set κ, inside M U = span ℤ (b '' S) ∧ U = span ℝ (b.ofZLatticeBasis ℝ M '' S) := by
  apply simultaneous h (by positivity)
  by_cases z : n₀ = 0
  · simp [z]
  have m : (1 : ℝ) ≤ n₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  have n : (finrank ℝ E : ℝ) ≤ n₀ := by exact_mod_cast size
  have sq : (n₀ : ℝ)^2 ≤ (n₀ : ℝ)^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) m
  rw [← mul_assoc, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have b : (2 * finrank ℝ E + 1) * (finrank ℝ E : ℝ) ≤ (3 * n₀) * (n₀ : ℝ) :=
    mul_le_mul (by linarith) n (by positivity) (by positivity)
  linarith [sq_nonneg (n₀ : ℝ)]

end Persistence.Adaptation
