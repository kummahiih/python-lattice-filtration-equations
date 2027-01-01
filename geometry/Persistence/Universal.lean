import Persistence.Geometry

/-! CCXXIX §3, the complete modulus interval in the real Euclidean metric. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M N : Submodule ℤ E} {U V W : Submodule ℝ E} {m : ℕ} {a b q : ℝ}

def dim (V : Submodule ℝ E) : ℝ := finrank ℝ V
def score (M : Submodule ℤ E) (V : Submodule ℝ E) (q : ℝ) := cost M V - q * dim V
def Supports (M : Submodule ℤ E) (V : Submodule ℝ E) (q : ℝ) : Prop :=
  Full M V ∧ ∀ T, Full M T → score M V q ≤ score M T q
def Exposes (M : Submodule ℤ E) (V : Submodule ℝ E) (q : ℝ) : Prop :=
  Full M V ∧ ∀ T, Full M T → T ≠ V → score M V q < score M T q

/-- A vertex of the lower polygon has supporting lines of two distinct slopes. -/
def Vertex (M : Submodule ℤ E) (V : Submodule ℝ E) : Prop :=
  ∃ l r : ℝ, l < r ∧ Supports M V l ∧ Supports M V r

/-- A supporting chord with a contact point on each side of its rank interval.
The contact points need not be the extreme points of that face. -/
structure Face (M : Submodule ℤ E) (U V : Submodule ℝ E) (t : ℝ) : Prop where
  lt : U < V
  left : Supports M U t
  right : Supports M V t

structure Between (M N : Submodule ℤ E) (m : ℕ) : Prop where
  pos : 0 < m
  lower : ∀ x ∈ M, m • x ∈ N
  upper : N ≤ M

theorem Between.full (d : Between M N m) : Full M U ↔ Full N U :=
  ⟨Full.mono_mod d.pos d.lower,fun k =>
    le_antisymm sect_span_le (k.ge.trans (span_mono (fun _ hx => ⟨d.upper hx.1,hx.2⟩)))⟩

theorem Between.bounds [DiscreteTopology M] (d : Between M N m)
    (hu : Full M U) (hv : Full M V) (sub : U ≤ V) :
    cost M V - cost M U ≤ cost N V - cost N U ∧
    cost N V - cost N U ≤ cost M V - cost M U + Real.logb 2 m * (dim V - dim U) := by
  have := discrete_sub d.upper
  constructor
  · have el := compare (d.full.mp hu) (d.full.mp hv) sub (fun _ => d.full.mpr)
      (by norm_num : (0:ℝ) < 1) (fun x hx => ⟨x,d.upper hx.1,by simp⟩)
    simpa using el
  · exact compare hu hv sub (fun _ => d.full.mp) (Nat.cast_pos.mpr d.pos)
      (fun x hx => ⟨m • x,d.lower x hx.1,by rw [map_nsmul,Nat.cast_smul_eq_nsmul]⟩)

/-- The single adverse placement is the inverse image of a complement modulo m. -/
structure Worst (M N : Submodule ℤ E) (V : Submodule ℝ E) (m : ℕ) : Prop extends Between M N m where
  shrink : ∀ x ∈ sect N V, ∃ y ∈ M, x = m • y
  lift : ∀ x ∈ M, ∃ y ∈ N, proj V y = proj V x

theorem worst_exists [DiscreteTopology M] (V : Submodule ℝ E) (hm : 0 < m) :
    ∃ N, Worst M N V m := by
  let f := (proj V).comp M.subtype
  have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsAddTorsionFree E := .of_module_rat _
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨z,x,hx⟩; exact ⟨x,Subtype.ext hx⟩))
  let r : M →ₗ[ℤ] M := LinearMap.id - s.comp f.rangeRestrict
  let D := LinearMap.range (m • (LinearMap.id : M →ₗ[ℤ] M))
  let N := (D.comap r).map M.subtype
  refine ⟨N, ⟨⟨hm,?_,?_⟩,?_,?_⟩⟩
  · intro x hx
    refine ⟨m • (⟨x,hx⟩ : M),?_,rfl⟩
    exact ⟨r ⟨x,hx⟩, (map_nsmul r m _).symm⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · rintro x ⟨⟨z,hz,rfl⟩,xv⟩
    obtain ⟨w,hw⟩ := hz
    have eq : f.rangeRestrict z = 0 := Subtype.ext (proj_zero.mpr xv)
    change m • w = z - s (f.rangeRestrict z) at hw
    rw [eq,map_zero,sub_zero] at hw
    exact ⟨w,w.2,congrArg Subtype.val hw.symm⟩
  · intro x hx
    let a := f.rangeRestrict ⟨x,hx⟩
    have eq : f.rangeRestrict (s a) = a := LinearMap.congr_fun hs a
    refine ⟨s a,⟨s a,?_,rfl⟩,congrArg Subtype.val eq⟩
    change s a - s (f.rangeRestrict (s a)) ∈ D
    rw [eq,sub_self]
    exact D.zero_mem

theorem Worst.exact [DiscreteTopology M] (d : Worst M N V m)
    (hu : Full M U) (hv : Full M V) (hw : Full M W) (uv : U ≤ V) (vw : V ≤ W) :
    cost N V - cost N U = cost M V - cost M U + Real.logb 2 m * (dim V - dim U) ∧
    cost N W - cost N V = cost M W - cost M V := by
  have := discrete_sub d.upper
  have pos : (0:ℝ) < m := Nat.cast_pos.mpr d.pos
  have low := d.toBetween.bounds hu hv uv
  have high := d.toBetween.bounds hv hw vw
  constructor
  · have aux := compare (d.toBetween.full.mp hu) (d.toBetween.full.mp hv) uv
      (fun _ => d.toBetween.full.mpr) (inv_pos.mpr pos) (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := d.shrink x hx
        exact ⟨y,hy,by rw [← Nat.cast_smul_eq_nsmul ℝ,proj_smul,inv_smul_smul₀ pos.ne']⟩)
    rw [Real.logb_inv] at aux
    exact le_antisymm low.2 (by unfold dim; linarith)
  · have aux := compare hv hw vw (fun _ => d.toBetween.full.mp)
      (by norm_num : (0:ℝ) < 1) (by
        intro x hx
        obtain ⟨y,hy,eq⟩ := d.lift x hx.1
        exact ⟨y,hy,by simpa using eq⟩)
    exact le_antisymm (by simpa using aux) high.1

theorem dim_strict (h : U < V) : dim U < dim V := by
  unfold dim
  exact_mod_cast finrank_lt_finrank_of_lt h

theorem Face.tie (f : Face M U V a) : cost M V - cost M U = a * (dim V - dim U) := by
  have s := f.left.2 V f.right.1
  have t := f.right.2 U f.left.1
  unfold score at *
  linarith

/-- Incoming and outgoing chords bound every competitor, including incomparable ones. -/
theorem margin [DiscreteTopology M] (l : Supports M V a) (r : Supports M V b)
    (d : Between M N m) (t : Full N W) (q : ℝ) :
    (q - (a + Real.logb 2 m)) * (dim V - dim (V ⊓ W)) +
      (b - q) * (dim (V ⊔ W) - dim V) ≤ score N W q - score N V q := by
  have := discrete_sub d.upper
  have h := d.full.mpr t
  have lo := l.2 _ (l.1.inf h)
  have hi := r.2 _ (l.1.sup h)
  have dn := (d.bounds (l.1.inf h) l.1 inf_le_left).2
  have up := (d.bounds l.1 (l.1.sup h) le_sup_left).1
  have sub := submodular (d.full.mp l.1) t
  have rank : dim (V ⊔ W) + dim (V ⊓ W) = dim V + dim W := by
    unfold dim
    exact_mod_cast V.finrank_sup_add_finrank_inf_eq W
  unfold score at *
  linarith [congrArg (fun z : ℝ => q * z) rank]



theorem dim_mono (h : U ≤ V) : dim U ≤ dim V := by
  unfold dim
  exact_mod_cast finrank_mono h

theorem support [DiscreteTopology M] (l : Supports M V a) (r : Supports M V b)
    (d : Between M N m) (lo : a + Real.logb 2 m ≤ q) (hi : q ≤ b) : Supports N V q := by
  refine ⟨d.full.mp l.1,fun T ht => sub_nonneg.mp ?_⟩
  exact le_trans (add_nonneg
    (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (dim_mono inf_le_left)))
    (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (dim_mono le_sup_left))))
    (margin l r d ht q)

theorem expose [DiscreteTopology M] (l : Supports M V a) (r : Supports M V b)
    (d : Between M N m) (lo : a + Real.logb 2 m < q) (hi : q < b) : Exposes N V q := by
  refine ⟨d.full.mp l.1,?_⟩
  intro T ht ne
  apply sub_pos.mp
  apply lt_of_lt_of_le _ (margin l r d ht q)
  rcases (inf_le_left : V ⊓ T ≤ V).eq_or_lt with he|hlt
  · have hlt : V < V ⊔ T := lt_of_le_of_ne le_sup_left (fun e => ne
      (le_antisymm (e.symm ▸ (le_sup_right : T ≤ V ⊔ T)) ((inf_eq_left.mp he))))
    rw [he, sub_self,mul_zero,zero_add]
    exact mul_pos (sub_pos.mpr hi) (sub_pos.mpr (dim_strict hlt))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr lo) (sub_pos.mpr (dim_strict hlt)))
      (mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr (dim_mono le_sup_left)))

theorem Worst.ties [DiscreteTopology M] (d : Worst M N V m)
    (l : Face M U V a) (r : Face M V W b) (q : ℝ) :
    score N V q - score N U q = (a + Real.logb 2 m - q) * (dim V - dim U) ∧
    score N W q - score N V q = (b - q) * (dim W - dim V) := by
  obtain ⟨e,f⟩ := d.exact l.left.1 l.right.1 r.right.1 l.lt.le r.lt.le
  unfold score
  constructor <;> linarith [l.tie,r.tie]

theorem Worst.closed [DiscreteTopology M] (d : Worst M N V m)
    (l : Face M U V a) (r : Face M V W b) (q : ℝ) :
    Supports N V q ↔ a + Real.logb 2 m ≤ q ∧ q ≤ b := by
  refine ⟨fun h => ?_,fun h => support l.right r.left d.toBetween h.1 h.2⟩
  have e := d.ties l r q
  have p := h.2 U (d.toBetween.full.mp l.left.1)
  have s := h.2 W (d.toBetween.full.mp r.right.1)
  constructor
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
      (e.1 ▸ sub_nonpos.mpr p : (a + Real.logb 2 m - q) * (dim V - dim U) ≤ 0)
      (sub_pos.mpr (dim_strict l.lt)))
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (e.2 ▸ sub_nonneg.mpr s : 0 ≤ (b - q) * (dim W - dim V))
      (sub_pos.mpr (dim_strict r.lt)))

theorem Worst.strict [DiscreteTopology M] (d : Worst M N V m)
    (l : Face M U V a) (r : Face M V W b) (q : ℝ) :
    Exposes N V q ↔ a + Real.logb 2 m < q ∧ q < b := by
  refine ⟨fun h => ?_,fun h => expose l.right r.left d.toBetween h.1 h.2⟩
  have e := d.ties l r q
  have p := h.2 U (d.toBetween.full.mp l.left.1) l.lt.ne
  have s := h.2 W (d.toBetween.full.mp r.right.1) r.lt.ne'
  constructor
  · by_contra! h
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (dim_mono l.lt.le))]
  · by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (dim_mono r.lt.le))]


/-- The complete common weak and strict price intervals, also for reversed endpoints. -/
theorem common_prices [DiscreteTopology M] (l : Face M U V a) (r : Face M V W b)
    (hm : 0 < m) (q : ℝ) :
    ((∀ N, Between M N m → Supports N V q) ↔ a + Real.logb 2 m ≤ q ∧ q ≤ b) ∧
    ((∀ N, Between M N m → Exposes N V q) ↔ a + Real.logb 2 m < q ∧ q < b) := by
  obtain ⟨N,d⟩ := worst_exists (M := M) V hm
  exact ⟨⟨fun h => (d.closed l r q).mp (h N d.toBetween),
           fun h _ e => support l.right r.left e h.1 h.2⟩,
         ⟨fun h => (d.strict l r q).mp (h N d.toBetween),
           fun h _ e => expose l.right r.left e h.1 h.2⟩⟩

/-- CCXXIX 3.1. The hypotheses on the old polygon are two actual supporting
chords in the set of all rational section volumes. They allow flat faces. -/
theorem universal [DiscreteTopology M] (l : Face M U V a) (r : Face M V W b)
    (hm : 0 < m) :
    ((∀ N, Between M N m → Vertex N V) ↔
      ∃ q, ∀ N, Between M N m → Exposes N V q) ∧
    ((∀ N, Between M N m → Vertex N V) ↔ Real.logb 2 m < b - a) := by
  obtain ⟨N,d⟩ := worst_exists (M := M) V hm
  have eq : (∀ N, Between M N m → Vertex N V) ↔ Real.logb 2 m < b - a := by
    constructor
    · intro h
      obtain ⟨s,t,st,hs,ht⟩ := h N d.toBetween
      linarith [((d.closed l r s).mp hs).1, ((d.closed l r t).mp ht).2]
    · intro gap J hj
      exact ⟨a + Real.logb 2 m, b, by linarith,
        support l.right r.left hj le_rfl (by linarith),
        support l.right r.left hj (by linarith) le_rfl⟩
  refine ⟨eq.trans ⟨?_,?_⟩,eq⟩
  · intro gap
    exact ⟨(a + Real.logb 2 m + b)/2,(common_prices l r hm _).2.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨q,h⟩
    obtain ⟨h₁,h₂⟩ := (common_prices l r hm q).2.mp h
    linarith

theorem equality_loss [DiscreteTopology M] (l : Face M U V a) (r : Face M V W b)
    (hm : 0 < m) (tie : Real.logb 2 m = b - a) :
    ∃ N, Between M N m ∧ ¬ Vertex N V ∧ Supports N V b ∧
      score N U b = score N V b ∧ score N W b = score N V b := by
  obtain ⟨N,d⟩ := worst_exists (M := M) V hm
  have e := d.ties l r b
  rw [show a + Real.logb 2 m = b by linarith, sub_self, zero_mul, zero_mul] at e
  refine ⟨N,d.toBetween,?_,(d.closed l r b).mpr ⟨by linarith, le_rfl⟩,
    (sub_eq_zero.mp e.1).symm,sub_eq_zero.mp e.2⟩
  rintro ⟨s,t,st,hs,ht⟩
  linarith [((d.closed l r s).mp hs).1, ((d.closed l r t).mp ht).2]

/-- Largest symmetric closed interval of support for the entire family. -/
theorem optimal_margin [DiscreteTopology M] (l : Face M U V a) (r : Face M V W b)
    (hm : 0 < m) (gap : Real.logb 2 m < b - a) :
    let mid := (a + Real.logb 2 m + b) / 2
    let rad := (b - a - Real.logb 2 m) / 2
    (∀ p, |p - mid| ≤ rad → ∀ N, Between M N m → Supports N V p) ∧
    ∀ x δ, (∀ p : ℝ, |p - x| ≤ δ → ∀ N, Between M N m → Supports N V p) →
      δ ≤ rad ∧ (δ = rad → x = mid) := by
  dsimp
  constructor
  · intro p hp
    rw [abs_le] at hp
    exact (common_prices l r hm p).1.mpr ⟨by linarith, by linarith⟩
  · intro x δ ball
    by_cases h : δ < 0
    · exact ⟨by linarith, by intro; linarith⟩
    have low := ((common_prices l r hm _).1.mp (ball (x-δ)
      (by rw [abs_le]; constructor <;> linarith))).1
    have high := ((common_prices l r hm _).1.mp (ball (x+δ)
      (by rw [abs_le]; constructor <;> linarith))).2
    exact ⟨by linarith,by intro; linarith⟩
