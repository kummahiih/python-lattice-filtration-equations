import Persistence.Semistable
import Persistence.Saturation

/-! CCXXX §8. Count rational sections with a bounded normalized cost. -/
noncomputable section
namespace Persistence.Counting
open Module Submodule Adaptation
set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : Submodule ℤ E} [DiscreteTopology M]
    {U V X : Submodule ℝ E} {b t r : ℕ} {δ : ℝ}

/-- Even one-sided containment modulo b forces an index penalty on
the directions in the join outside U. -/
theorem penalty (h : Normalized M) (hu : Full M U) (hv : Full M V)
    (hb : 0 < b) (same : sect M V ≤ fixSection M U b) :
    Real.logb 2 b * (dim (U ⊔ V) - dim U) ≤ cost M U + cost M V := by
  have d := fixSection_between M U hb
  have := discrete_sub d.upper
  have sub := submodular (d.full.mp hu) (d.full.mp hv)
  have f := fixSection_block hu (hu.sup hv) le_rfl le_sup_left hb
  rw [f.2.1, f.2.2, (cost_restrict d.upper same hv).2] at sub
  have he := (cost_restrict d.upper (U := U ⊓ V) (fun _ hx =>
    mem_sup_left (show _ ∈ sect M U from ⟨hx.1,hx.2.1⟩)) (hu.inf hv)).2
  rw [he] at sub
  linarith [h.nonneg (hu.inf hv), h.nonneg (hu.sup hv)]

/-- A rank-t extension splits through t coordinates. Padding unused
coordinates makes the target uniform even if the actual rank varies. -/
theorem split (hx : Full M X) (hu : Full M U) (xu : X ≤ U)
    (rank : finrank ℝ U ≤ finrank ℝ X + t) :
    ∃ (f : sect M U →ₗ[ℤ] Fin t → ℤ) (g : (Fin t → ℤ) →ₗ[ℤ] sect M U),
    (∀ x : sect M U, (x : E) - (g (f x) : E) ∈ X) ∧
    (∀ x : sect M U, (x : E) ∈ X → f x = 0) := by
  let p := project M X U
  have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsAddTorsionFree E := .of_module_rat _
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨z,x,hx⟩; exact ⟨x,Subtype.ext hx⟩))
  have small : finrank ℤ p.range ≤ t := by
    have e := proj_rank hx hu xu
    change finrank ℤ p.range + _ = _ at e
    omega
  let B := (finBasis ℤ p.range).equivFun
  let q := B.symm.toLinearMap.comp (LinearMap.funLeft ℤ ℤ (Fin.castLE small))
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨z,hz⟩ := Function.Injective.surjective_comp_right (Fin.castLE_injective small)
      (B x)
    refine ⟨z, ?_⟩
    change B.symm (z ∘ Fin.castLE small) = x
    change z ∘ Fin.castLE small = B x at hz
    rw [hz, LinearEquiv.symm_apply_apply]
  obtain ⟨a,ha⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨a.comp p.rangeRestrict, s.comp q, fun x => proj_zero.mp ?_, ?_⟩
  · rw [map_sub, sub_eq_zero]
    have eq : q (a (p.rangeRestrict x)) = p.rangeRestrict x := LinearMap.congr_fun ha _
    have eq' : p.rangeRestrict (s (p.rangeRestrict x)) = p.rangeRestrict x :=
      LinearMap.congr_fun hs _
    simp only [LinearMap.comp_apply, eq]
    exact congrArg Subtype.val eq'.symm
  · intro x h
    have hz : p.rangeRestrict x = 0 := Subtype.ext (proj_zero.mpr h)
    rw [LinearMap.comp_apply, hz, map_zero]

variable {L D : Type} [AddCommGroup L] [Module ℤ L] [AddCommGroup D] [Module ℤ D]

def code {a c : ℕ} (b : ℕ) (A : Basis (Fin a) ℤ D) (B : Basis (Fin c) ℤ L)
    (f : D →ₗ[ℤ] L) (i : Fin a) (j : Fin c) : ZMod b := (B.equivFun (f (A i)) j : ℤ)

/-- Equal matrix codes imply pointwise congruence, over composite moduli too. -/
theorem congruent {a c : ℕ} {A : Basis (Fin a) ℤ D} {B : Basis (Fin c) ℤ L}
    {f g : D →ₗ[ℤ] L} (h : code b A B f = code b A B g) (x : D) :
    ∃ y : L, f x - g x = (b : ℤ) • y := by
  have div (j : Fin c) : (b : ℤ) ∣ B.equivFun (f x - g x) j := by
    let l := (Int.castRingHom (ZMod b)).toAddMonoidHom.toIntLinearMap.comp
      ((LinearMap.proj j).comp B.equivFun.toLinearMap)
    have eq : l.comp f = l.comp g :=
      A.ext (fun i => congrFun (congrFun h i) j)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change l (f x - g x) = 0
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun eq x
  choose z hz using div
  refine ⟨B.equivFun.symm z, B.equivFun.injective ?_⟩
  rw [map_zsmul, LinearEquiv.apply_symm_apply]
  exact funext hz

def put (M : Submodule ℤ E) (U : Submodule ℝ E) : sect M U →ₗ[ℤ] M :=
  inclusion inf_le_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] in
theorem lift {x y z : M} (e : x - y = (b : ℤ) • z) (hy : (y : E) ∈ V) :
    (x : E) ∈ fixSection M V b := by
  rw [natCast_zsmul] at e
  have eq := congrArg Subtype.val (sub_eq_iff_eq_add.mp e)
  rw [show (x : E) = b • (z : E) + y from eq]
  exact add_mem (mem_sup_right ⟨z,z.2,rfl⟩) (mem_sup_left (show _ ∈ sect M V from ⟨y.2,hy⟩))

/-- If V is close in rank to a reference U, encode V by at most t
equations in U and t additional generators. No invertibility of a
particular minor modulo a prime power is needed. -/
theorem short_code (hu : Full M U) (hv : Full M V)
    (u : finrank ℝ U ≤ finrank ℝ ↥(U ⊓ V) + t)
    (v : finrank ℝ V ≤ finrank ℝ ↥(U ⊓ V) + t) (b : ℕ) :
    ∃ (f : sect M U →ₗ[ℤ] Fin t → ℤ) (g : (Fin t → ℤ) →ₗ[ℤ] M),
      (∀ x ∈ sect M V, ∃ (y : sect M U) (z : Fin t → ℤ), f y = 0 ∧ x = (y : E) + g z) ∧
      (∀ y : sect M U, ∀ z, f y = (b : ℤ) • z → (y : E) ∈ fixSection M V b) ∧
      (∀ z, (g z : E) ∈ V) := by
  obtain ⟨f,s,hf,hf'⟩ := split (hu.inf hv) hu inf_le_left u
  obtain ⟨a,g,hg,_⟩ := split (hu.inf hv) hv inf_le_right v
  refine ⟨f, (put M V).comp g, ?_, ?_, fun z => (g z).2.2⟩
  · intro x hx
    let x' : sect M V := ⟨x,hx⟩
    let y : sect M U := ⟨x - (g (a x') : E), M.sub_mem hx.1 (g (a x')).2.1, (hg x').1⟩
    exact ⟨y,a x',hf' y (hg x'),(sub_add_cancel x (g (a x') : E)).symm⟩
  · intro y z hz
    refine lift (x := put M U y) (y := put M U (y - s (f y))) (z := put M U (s z)) ?_ (hf y).2
    rw [map_sub,sub_sub_cancel,hz,map_zsmul,map_zsmul]

def Cheap (M : Submodule ℤ E) (r : ℕ) (δ : ℝ) (U : Submodule ℝ E) :=
  Full M U ∧ finrank ℝ U = r ∧ cost M U ≤ r * δ

theorem near (h : Normalized M) (hu : Cheap M r δ U) (hv : Cheap M r δ V)
    (hb : 0 < b) (same : sect M V ≤ fixSection M U b) :
    Real.logb 2 b * ((r - (finrank ℝ ↥(U ⊓ V) : ℝ))) ≤ 2 * r * δ := by
  have e : dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
    unfold dim
    exact_mod_cast U.finrank_sup_add_finrank_inf_eq V
  have p := penalty h hu.1 hv.1 hb same
  have eq : dim (U ⊔ V) - dim U = r - (finrank ℝ ↥(U ⊓ V) : ℝ) := by
    unfold dim at *
    rw [hv.2.1] at e
    linarith
  rw [eq] at p
  linarith [hu.2.2,hv.2.2]

theorem separated (h : Normalized M) (hu : Cheap M r δ U) (hv : Cheap M r δ V)
    (hb : 0 < b) (same : sect M V ≤ fixSection M U b) (enough : 2 * r * δ < Real.logb 2 b)
    (pos : 0 ≤ δ) : U = V := by
  have p := near h hu hv hb same
  have eq : finrank ℝ ↥(U ⊓ V) = r := by
    have le := (finrank_mono (inf_le_left : U ⊓ V ≤ U)).trans hu.2.1.le
    by_contra ne
    have lt : (finrank ℝ ↥(U ⊓ V) : ℝ) + 1 ≤ r := by exact_mod_cast (show finrank ℝ ↥(U ⊓ V) + 1 ≤ r by omega)
    have hlog : 0 ≤ Real.logb 2 b := le_trans (by positivity) enough.le
    nlinarith
  exact (eq_of_le_of_finrank_eq inf_le_left (eq.trans hu.2.1.symm)).symm.trans
    (eq_of_le_of_finrank_eq inf_le_right (eq.trans hv.2.1.symm))

abbrev Mat (a c b : ℕ) := Fin a → Fin c → ZMod b

variable [IsZLattice ℝ M] {ι : Type} {W : ι → Submodule ℝ E}

/-- Record a section basis in ambient coordinates modulo two. -/
theorem coarse (cheap : ∀ i, Cheap M r δ (W i)) :
    ∃ k : ι → Mat r (finrank ℝ E) 2,
      ∀ i j, k i = k j → sect M (W i) ≤ fixSection M (W j) 2 := by
  let A := Pi.basisFun ℤ (Fin r)
  let B := finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)
  let e (i : ι) := (finBasisOfFinrankEq ℤ (sect M (W i))
    ((cheap i).1.rank.trans (cheap i).2.1)).equivFun
  let g (i : ι) := (put M (W i)).comp (e i).symm.toLinearMap
  refine ⟨fun i => code 2 A B (g i), fun i j he x hx => ?_⟩
  let z := e i ⟨x,hx⟩
  obtain ⟨y,hy⟩ := congruent (b := 2) (A := A) (B := B) (f := g i) (g := g j) he z
  have eq : g i z = put M (W i) ⟨x,hx⟩ := by simp [g,z]
  rw [eq] at hy
  exact lift hy ((e j).symm z).2.2

/-- Two matrices suffice to distinguish members of each class. -/
theorem fine (h : Normalized M) (cheap : ∀ i, Cheap M r δ (W i))
    (same : ∀ i j, sect M (W i) ≤ fixSection M (W j) 2)
    (hb : 0 < b) (enough : 2 * r * δ < Real.logb 2 b) (pos : 0 ≤ δ)
    (t : ℕ) (ht : ⌊2 * r * δ⌋₊ ≤ t) :
    ∃ k : ι → Mat r t b × Mat t (finrank ℝ E) b, ∀ i j, k i = k j → W i = W j := by
  classical
  by_cases ne : Nonempty ι
  · obtain ⟨a⟩ := ne
    have d (i : ι) : r ≤ finrank ℝ ↥(W a ⊓ W i) + t := by
      have p := near h (cheap a) (cheap i) (by decide : 0 < 2) (same i a)
      rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), one_mul] at p
      have lo := (finrank_mono (inf_le_left : W a ⊓ W i ≤ W a)).trans (cheap a).2.1.le
      have small : r - finrank ℝ ↥(W a ⊓ W i) ≤ ⌊2 * r * δ⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub lo]
        exact p
      omega
    choose f g data using fun i => short_code (cheap a).1 (cheap i).1
      (t := t) (by rw [(cheap a).2.1]; exact d i) (by rw [(cheap i).2.1]; exact d i) b
    let A := finBasisOfFinrankEq ℤ (sect M (W a)) ((cheap a).1.rank.trans (cheap a).2.1)
    let B := finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)
    let T := Pi.basisFun ℤ (Fin t)
    refine ⟨fun i => (code b A T (f i), code b T B (g i)), fun i j eq => ?_⟩
    symm
    apply separated h (cheap j) (cheap i) hb _ enough pos
    intro x hx
    obtain ⟨y,z,fy,rfl⟩ := (data i).1 x hx
    obtain ⟨v,hv⟩ := congruent (b := b) (A := A) (B := T) (f := f j) (g := f i)
      (congrArg Prod.fst eq.symm) y
    rw [fy, sub_zero] at hv
    obtain ⟨w,hw⟩ := congruent (b := b) (A := T) (B := B) (f := g i) (g := g j)
      (congrArg Prod.snd eq) z
    exact add_mem ((data j).2.1 _ _ hv) (lift hw ((data j).2.2 z))
  · exact ⟨fun _ => 0, fun i => (ne ⟨i⟩).elim⟩

theorem count (h : Normalized M) (hb : 0 < b) (enough : 2 * r * δ < Real.logb 2 b)
    (pos : 0 ≤ δ) :
    let m := finrank ℝ E
    let t := ⌊2 * r * δ⌋₊
    {U | Cheap M r δ U}.Finite ∧
    {U | Cheap M r δ U}.ncard ≤ (2 ^ m)^r * ((b ^ t)^r * (b ^ m)^t) := by
  classical
  intro m t
  let S := {U | Cheap M r δ U}
  obtain ⟨k,hk⟩ := coarse (M := M) (W := fun U : S => U.val) (fun U => U.property)
  let F (i) := {U : S // k U = i}
  choose l hl using fun i => fine h (W := fun x : F i => x.val.val)
    (fun x => x.val.property) (fun x y => hk _ _ (x.property.trans y.property.symm))
    hb enough pos t le_rfl
  let e := fun U : S => (k U,l (k U) ⟨U,rfl⟩)
  have he : Function.Injective e := by
    intro U V eq
    have ek : k U = k V := congrArg Prod.fst eq
    have el : l (k U) ⟨U,rfl⟩ = l (k U) ⟨V,ek.symm⟩ := by
      refine (congrArg Prod.snd eq).trans ?_
      generalize k U = i at *
      subst i
      rfl
    exact Subtype.ext (hl _ _ _ el)
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective _ he), ?_⟩
  rw [Set.ncard_def]
  apply (Nat.card_le_card_of_injective e he).trans
  simp [Mat, Nat.card_eq_fintype_card, ZMod.card, m]

def K (n : ℕ) := 1 + ⌊Real.logb 2 n⌋₊

def B (n : ℕ) : ℝ := (2 : ℝ) ^ ((n : ℝ) + 2 * K n * Real.logb 2 n)

theorem estimate {m n : ℕ} (hm : m ≤ n) (hr : r ≤ m) (pos : 0 ≤ δ)
    (budget : 2 * n * δ < Real.logb 2 n) :
    let k := K n
    let t := ⌊2 * r * δ⌋₊
    (((2 ^ m)^r * (((2 ^ k) ^ t)^r * ((2 ^ k) ^ m)^t) : ℕ) : ℝ) ≤ B n ^ r := by
  intro k t
  have ht : (t : ℝ) ≤ 2 * r * δ := Nat.floor_le (by positivity)
  have a : (r : ℝ) ≤ n := by exact_mod_cast hr.trans hm
  have d : (m : ℝ) ≤ n := by exact_mod_cast hm
  have p : (t : ℝ) * n ≤ Real.logb 2 n * r :=
    calc
      _ ≤ 2 * r * δ * n := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 2 * n * δ * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right budget.le (by positivity)
  have v : (t : ℝ) * r ≤ Real.logb 2 n * r :=
    (mul_le_mul_of_nonneg_left a (by positivity)).trans p
  have w : (m : ℝ) * t ≤ Real.logb 2 n * r := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans p
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, B,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  change _ ≤ ((n : ℝ) + 2 * k * Real.logb 2 n) * r
  linarith [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) k)]

theorem section_budget {n : ℕ} (hn : 2 ≤ n)
    (cap : δ ≤ 1 / (2 * (n : ℝ)) * Real.logb 2 ((n : ℝ)^n / (n + 1 : ℝ)^(n-1))) :
    2 * n * δ < Real.logb 2 n := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have budget : 2 * n * δ < Real.logb 2 n := by
    have le := mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 2 * n by positivity)
    rw [← mul_assoc, mul_one_div, div_self (by positivity), one_mul] at le
    refine le.trans_lt ((Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2)
      (by positivity) pn).mpr ?_)
    rw [div_lt_iff₀ (by positivity)]
    calc
      (n : ℝ)^n = n * (n : ℝ)^(n-1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ < _ := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (by linarith) pn.le (by omega)) pn
  exact budget

theorem modulus_budget {n : ℕ} (hr : r ≤ n) (pos : 0 ≤ δ)
    (budget : 2 * n * δ < Real.logb 2 n) :
    2 * r * δ < Real.logb 2 ((2 ^ K n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have a : (r : ℝ) ≤ n := by exact_mod_cast hr
  refine lt_trans (lt_of_le_of_lt (by nlinarith : 2 * r * δ ≤ 2 * n * δ) budget) ?_
  unfold K
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact Nat.lt_floor_add_one _

/-- The preimage of the reduction is the section plus the modulus
times the lattice. This gives injectivity at the exact modulus in §8. -/
theorem cheap_injOn (h : Normalized M) {n : ℕ} (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n)
    (r : ℕ) (cap : δ ≤ 1 / (2 * (n : ℝ)) * Real.logb 2 ((n : ℝ)^n / (n + 1 : ℝ)^(n-1))) :
    Set.InjOn (fun U => fixSection M U (2 ^ K n)) {U | Cheap M r δ U} := by
  intro U hu V hv eq
  have hr := hu.2.1.ge.trans (U.finrank_le.trans hm)
  by_cases pos : 0 ≤ δ
  · have sub : sect M V ≤ fixSection M U (2 ^ K n) := by
      change fixSection M U _ = fixSection M V _ at eq
      rw [eq]
      exact le_sup_left
    exact separated h hu hv (by positivity) sub (modulus_budget hr pos (section_budget hn cap)) pos
  have zero : r = 0 := by
    by_contra nz
    exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))
      (lt_of_not_ge pos)).not_ge ((h.nonneg hu.1).trans hu.2.2)
  exact (finrank_eq_zero.mp (hu.2.1.trans zero)).trans (finrank_eq_zero.mp (hv.2.1.trans zero)).symm

/-- CCXXX Lemma 8.1. Only the inequality at j = n in the definition
of the minimum c_*(n) is required. -/
theorem cheap_sections_nonneg (h : Normalized M) {n : ℕ} (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n)
    (r : ℕ) (pos : 0 ≤ δ)
    (cap : δ ≤ 1 / (2 * (n : ℝ)) * Real.logb 2 ((n : ℝ)^n / (n + 1 : ℝ)^(n-1))) :
    {U | Cheap M r δ U}.Finite ∧ ({U | Cheap M r δ U}.ncard : ℝ) ≤ B n ^ r := by
  have budget := section_budget hn cap
  by_cases hr : r ≤ finrank ℝ E
  · have enough := modulus_budget (hr.trans hm) pos budget
    obtain ⟨fin,bd⟩ := count h (by positivity : 0 < 2 ^ K n) enough pos
    exact ⟨fin, (Nat.cast_le.mpr bd).trans (estimate hm hr pos budget)⟩
  · have e : {U | Cheap M r δ U} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro U hu
      exact hr (hu.2.1.ge.trans U.finrank_le)
    rw [e, Set.ncard_empty, Nat.cast_zero]
    exact ⟨Set.finite_empty, by unfold B; positivity⟩

/-- Original minimum-cutoff formulation, with δ ≤ min expressed by
one inequality at each j. Negative allowances and rank zero are included. -/
theorem cheap_sections (h : Normalized M) {n : ℕ} (hn : 2 ≤ n) (hm : finrank ℝ E ≤ n)
    (r : ℕ) (cap : ∀ j : ℕ, 2 ≤ j → j ≤ n →
      δ ≤ 1 / (2 * (j : ℝ)) * Real.logb 2 ((j : ℝ)^j / (j + 1 : ℝ)^(j-1))) :
    {U | Cheap M r δ U}.Finite ∧ ({U | Cheap M r δ U}.ncard : ℝ) ≤ B n ^ r := by
  by_cases pos : 0 ≤ δ
  · exact cheap_sections_nonneg h hn hm r pos (cap n hn le_rfl)
  have sub : {U | Cheap M r δ U} ⊆ {⊥} := by
    intro U hu
    have hr : r = 0 := by
      by_contra nz
      exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))
        (lt_of_not_ge pos)).not_ge ((h.nonneg hu.1).trans hu.2.2)
    exact Submodule.finrank_eq_zero.mp (hu.2.1.trans hr)
  refine ⟨(Set.finite_singleton _).subset sub, ?_⟩
  have hc := Set.ncard_le_ncard sub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at hc
  refine (show ({U | Cheap M r δ U}.ncard : ℝ) ≤ 1 by exact_mod_cast hc).trans ?_
  have log : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  unfold B
  exact one_le_pow₀ (Real.one_le_rpow (by norm_num) (by positivity))

end Persistence.Counting
