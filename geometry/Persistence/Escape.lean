import Persistence.EscapeMetric

/-! CCXXIX §4.1. Exact escape distances for ordinary and one-prime
modifications. A witness of the bound is an actual embedded sublattice. -/
noncomputable section
namespace Persistence.Escape
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] {V : Submodule ℝ E}
    {a : ℝ} {m : ℕ}

theorem support_scale (ha : 0 < a) (q : ℝ) :
    Supports (dilate a M) V (q + Real.logb 2 a) ↔ Supports M V q := by
  have eq {U} (h : Full M U) : score (dilate a M) U (q + Real.logb 2 a) = score M U q := by
    rw [score,score,cost_dilate ha h]
    ring
  constructor
  · rintro ⟨f,s⟩
    have v := (full_dilate ha).mp f
    refine ⟨v,fun T t => ?_⟩
    rw [← eq v,← eq t]
    exact s _ ((full_dilate ha).mpr t)
  rintro ⟨f,s⟩
  refine ⟨(full_dilate ha).mpr f,fun T t => ?_⟩
  have u := (full_dilate ha).mp t
  rw [eq f,eq u]
  exact s _ u

theorem vertex_scale (ha : 0 < a) : Vertex (dilate a M) V ↔ Vertex M V := by
  constructor
  · rintro ⟨q,r,lt,l,h⟩
    refine ⟨q - Real.logb 2 a,r - Real.logb 2 a,sub_lt_sub_right lt _,
      (support_scale ha _).mp ?_,(support_scale ha _).mp ?_⟩
    · rwa [sub_add_cancel]
    rwa [sub_add_cancel]
  rintro ⟨q,r,lt,l,h⟩
  exact ⟨_,_,add_lt_add_left lt _,(support_scale ha q).mpr l,(support_scale ha r).mpr h⟩

theorem vertex_similar (h : Similar M N) : Vertex M V ↔ Vertex N V := by
  obtain ⟨q,p,rfl⟩ := h
  have qp : 0 < (q:ℝ) := by exact_mod_cast p
  have eq : dilate (q:ℝ)⁻¹ (dilate q N) = N := by
    rw [← mul_dilate,inv_mul_cancel₀ qp.ne',one_dilate]
  exact (vertex_scale (inv_pos.mpr qp)).symm.trans (by rw [eq])

variable [IsZLattice ℝ M]

/-- At every modulus the adverse placement has exactly that spread.
Any other enclosing rescaling has nonnegative log-scale by the quotient
above V and must pay the full section increase below V. -/
theorem worst_spread (f : Full M V) (lo : ⊥ < V) (hi : V < ⊤)
    (w : Worst M N V m) : spread M N = m := by
  have rel : Related M N := ⟨m,unscaled w.toBetween⟩
  refine le_antisymm (unscaled w.toBetween).bound ?_
  have hp := rel.attained.pos
  obtain ⟨q,hq,d⟩ := rel.attained
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have := discrete_sub w.upper
  have a := (d.bounds full_bot f bot_le).2
  have b := (d.bounds f full_top le_top).1
  obtain ⟨x,y⟩ := w.exact full_bot f full_top bot_le le_top
  rw [cost_dilate qp (w.toBetween.full.mp f),
    cost_dilate qp (w.toBetween.full.mp full_top)] at b
  rw [cost_dilate qp (w.toBetween.full.mp f),cost_dilate qp full_bot] at a
  have nonneg : 0 ≤ Real.logb 2 q := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (dim_strict hi))
    linarith only [b,y]
  have lt := sub_pos.mpr (dim_strict lo)
  have bound : Real.logb 2 m ≤ Real.logb 2 (spread M N) := by
    apply le_of_mul_le_mul_right _ lt
    linarith only [a,x,mul_nonneg nonneg lt.le]
  exact Nat.cast_le.mp ((Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr w.pos)
    (Nat.cast_pos.mpr hp)).mp bound)

def gap (M : Submodule ℤ E) (V : Submodule ℝ E) := outgoing M V - incoming M V

/-- Distances to losing lattices, with a restriction on the integral spread. -/
def losses (M : Submodule ℤ E) (V : Submodule ℝ E) (P : ℕ → Prop) : Set ℝ :=
  {x | ∃ (N : Submodule ℤ E) (_ : DiscreteTopology N) (_ : IsZLattice ℝ N),
    Related M N ∧ ¬ Vertex N V ∧ P (spread M N) ∧ distance M N = x}

variable (v : Vertex M V) (lo : ⊥ < V) (hi : V < ⊤)
include v lo hi

theorem lower [DiscreteTopology N] (f : Related M N) (lost : ¬ Vertex N V) :
    gap M V ≤ distance M N := by
  by_contra! h
  have keep := (persistence v lo hi f.attained.pos).2.1.mpr h
  obtain ⟨q,hq,d⟩ := f.attained
  exact lost ((vertex_scale (by exact_mod_cast hq : 0 < (q : ℝ))).mp (keep _ d))

theorem witness (hm : 0 < m) (large : gap M V ≤ Real.logb 2 m) :
    ∃ N, Worst M N V m ∧ ¬ Vertex N V ∧ spread M N = m := by
  obtain ⟨N,w,inc,out⟩ := (persistence v lo hi hm).2.2.2
  obtain ⟨_,_,_,s,_⟩ := v
  have := discrete_sub w.upper
  have := w.toBetween.lattice
  refine ⟨N,w,?_,worst_spread s.1 lo hi w⟩
  rw [vertex_iff (w.toBetween.full.mp s.1) lo hi,inc,out]
  unfold gap at large
  linarith

theorem least {P : ℕ → Prop} (hm : 0 < m) (ok : P m)
    (large : gap M V ≤ Real.logb 2 m)
    (small : ∀ n : ℕ, 0 < n → P n → gap M V ≤ Real.logb 2 n → m ≤ n) :
    IsLeast (losses M V P) (Real.logb 2 m) := by
  obtain ⟨N,w,lost,eq⟩ := witness v lo hi hm large
  have := discrete_sub w.upper
  have := w.toBetween.lattice
  refine ⟨⟨N,‹DiscreteTopology N›,‹IsZLattice ℝ N›,⟨m,unscaled w.toBetween⟩,lost,
    by rwa [eq],by rw [distance,eq]⟩,?_⟩
  rintro _ ⟨K,disc,lat,f,l,k,rfl⟩
  have pos := f.attained.pos
  exact (Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr pos)).mpr
    (Nat.cast_le.mpr (small _ pos k (lower v lo hi f l)))

/-- The nearest losing rational homothety class, with ties admitted. -/
theorem ordinary :
    IsLeast (losses M V (fun _ => True)) (Real.logb 2 (⌈(2:ℝ) ^ gap M V⌉₊ : ℕ)) := by
  have pos : 0 < (2:ℝ) ^ gap M V := by positivity
  have hp := Nat.ceil_pos.mpr pos
  have log := Real.logb_rpow (x:=gap M V) (by norm_num : (0:ℝ) < 2) (by norm_num)
  refine least v lo hi hp trivial ?_ ?_
  · exact log.ge.trans ((Real.logb_le_logb (by norm_num) pos (Nat.cast_pos.mpr hp)).mpr
      (Nat.le_ceil _))
  intro n hn _ le
  exact Nat.ceil_le.mpr ((Real.logb_le_logb (by norm_num) pos (Nat.cast_pos.mpr hn)).mp
    (log.le.trans le))

/-- The nearest losing class supported at p up to a rational homothety. -/
theorem prime (p : ℕ) (hp : p.Prime) :
    IsLeast (losses M V (fun m => ∃ n : ℕ, m = p ^ n))
      ((⌈gap M V / Real.logb 2 p⌉₊ : ℕ) * Real.logb 2 p) := by
  have log := Real.logb_pos (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  let k := ⌈gap M V / Real.logb 2 p⌉₊
  have eq (n : ℕ) : Real.logb 2 (↑(p^n:ℕ) : ℝ) = n * Real.logb 2 p := by
    rw [Nat.cast_pow,Real.logb_pow]
  rw [← eq]
  refine least v lo hi (pow_pos hp.pos k) ⟨k,rfl⟩ ?_ ?_
  · rw [eq]
    exact (div_le_iff₀ log).mp (Nat.le_ceil _)
  rintro _ _ ⟨n,rfl⟩ le
  rw [eq] at le
  exact Nat.pow_le_pow_right hp.pos (Nat.ceil_le.mpr ((div_le_iff₀ log).mpr le))

end Persistence.Escape
