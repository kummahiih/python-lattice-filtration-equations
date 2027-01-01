import Persistence.NoExtras

/-! Block endpoints on lifted rational sections. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M N : Submodule ℤ E} {U V W T : Submodule ℝ E} {vs : List (Submodule ℝ E)}
variable {m : ℕ}

def lastSlope (M : Submodule ℤ E) (W V : Submodule ℝ E) :=
  sSup ((fun U => slope M U V) '' {U | Full M U ∧ U < V ∧ W ≤ U})

def firstSlope (M : Submodule ℤ E) (V W : Submodule ℝ E) :=
  sInf ((fun W => slope M V W) '' {X | Full M X ∧ V < X ∧ X ≤ W})

variable [DiscreteTopology M] [IsZLattice ℝ M]

theorem lastSlope_attained (hw : Full M W) (h : W < V) :
    ∃ U, Full M U ∧ U < V ∧ W ≤ U ∧ slope M U V = lastSlope M W V ∧
      ∀ T, Full M T → T < V → W ≤ T → slope M T V ≤ lastSlope M W V := by
  let t := slope M W V
  let S := {T : Submodule ℝ E | Full M T ∧ T < V ∧ W ≤ T ∧ t ≤ slope M T V}
  have fin : S.Finite := (finite_better V t).subset fun T e =>
    ⟨e.1,(slope_right e.2.1 t).mp e.2.2.2⟩
  obtain ⟨U,hU,best⟩ := Set.exists_max_image S (fun T => slope M T V) fin
    ⟨W,hw,h,le_rfl,le_rfl⟩
  have mx (T) (ht : Full M T) (lt : T < V) (p : W ≤ T) : slope M T V ≤ slope M U V := by
    rcases le_total t (slope M T V) with k|k
    · exact best T ⟨ht,lt,p,k⟩
    · exact k.trans hU.2.2.2
  have e : lastSlope M W V = slope M U V := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨U,⟨hU.1,hU.2.1,hU.2.2.1⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,lt,p⟩,rfl⟩
    exact mx T ht lt p
  exact ⟨U,hU.1,hU.2.1,hU.2.2.1,e.symm,by rw [e]; exact mx⟩

theorem firstSlope_attained (hw : Full M W) (h : V < W) :
    ∃ X, Full M X ∧ V < X ∧ X ≤ W ∧ slope M V X = firstSlope M V W ∧
      ∀ T, Full M T → V < T → T ≤ W → firstSlope M V W ≤ slope M V T := by
  let t := slope M V W
  let S := {T : Submodule ℝ E | Full M T ∧ V < T ∧ T ≤ W ∧ slope M V T ≤ t}
  have fin : S.Finite := (finite_better V t).subset fun T e =>
    ⟨e.1,(slope_left e.2.1 t).mp e.2.2.2⟩
  obtain ⟨X,hW,best⟩ := Set.exists_min_image S (fun T => slope M V T) fin
    ⟨W,hw,h,le_rfl,le_rfl⟩
  have mn (T) (ht : Full M T) (lt : V < T) (p : T ≤ W) : slope M V X ≤ slope M V T := by
    rcases le_total (slope M V T) t with k|k
    · exact best T ⟨ht,lt,p,k⟩
    · exact hW.2.2.2.trans k
  have e : firstSlope M V W = slope M V X := by
    apply IsLeast.csInf_eq
    refine ⟨⟨X,⟨hW.1,hW.2.1,hW.2.2.1⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,lt,p⟩,rfl⟩
    exact mn T ht lt p
  exact ⟨X,hW.1,hW.2.1,hW.2.2.1,e.symm,by rw [e]; exact mn⟩



theorem last_iff (hu : Full M U) (hv : Full M V) (uv : U < V) (s : ℝ) :
    Supports (quotient M U V) (block U V) s ↔ lastSlope M U V ≤ s := by
  rw [← projected_support hu uv.le le_rfl]
  obtain ⟨T,ht,tv,ut,eq,mx⟩ := lastSlope_attained hu uv
  constructor
  · intro l
    exact eq.ge.trans ((slope_left tv s).mpr (l.best _ ht ut tv.le))
  · intro h
    refine ⟨hv,uv.le,le_rfl,fun X hx u x => ?_⟩
    rcases x.eq_or_lt with e|lt
    · rw [e]
    exact (slope_left lt s).mp ((mx X hx lt u).trans h)

theorem first_iff (hu : Full M U) (hv : Full M V) (uv : U < V) (s : ℝ) :
    Supports (quotient M U V) (block U U) s ↔ s ≤ firstSlope M U V := by
  rw [← projected_support hu le_rfl uv.le]
  obtain ⟨T,ht,ut,tv,eq,mn⟩ := firstSlope_attained hv uv
  constructor
  · intro l
    exact ((slope_right ut s).mpr (l.best _ ht ut.le tv)).trans eq.le
  · intro h
    refine ⟨hu,le_rfl,uv.le,fun X hx u x => ?_⟩
    rcases u.eq_or_lt with e|lt
    · rw [e]
    exact (slope_right lt s).mp (h.trans (mn X hx lt x))

def Pass (M : Submodule ℤ E) (U V : Submodule ℝ E) : List (Submodule ℝ E) → Prop
  | [] => True
  | W :: tail => lastSlope M U V < firstSlope M V W ∧ Pass M V W tail

theorem Cuts.passes (c : Cuts M U V vs) : Checks M U V vs ↔ Pass M U V vs := by
  induction c with
  | last => simp [Checks,Pass]
  | next hu uv c ih =>
    obtain ⟨hv,vw,hw⟩ := c.pair
    simp only [Checks,Pass,ih,Boundary,last_iff hu hv uv,first_iff hv hw vw]
    exact and_congr_left' ⟨by rintro ⟨a,b,h,l,r⟩; exact (l.trans_lt h).trans_le r,
      fun h => ⟨_,_,h,le_rfl,le_rfl⟩⟩

theorem survival (c : Cuts M ⊥ V vs) {ι : Type} (hist : ι → Submodule ℤ E)
    (bounds : ∀ i, Between M (hist i) m) :
    (∀ i, ∀ T ∈ V :: vs, Vertex (hist i) T) ↔ ∀ i, Pass (hist i) ⊥ V vs := by
  refine forall_congr' fun i => ?_
  have := discrete_sub (bounds i).upper
  have := (bounds i).lattice
  exact (boundary_tests (c.change (bounds i))).symm.trans (c.change (bounds i)).passes


/-- Monotonicity and the sharp upper bounds on both endpoint shifts.
If N=mM the lower bounds increase by the full shift as well. -/
theorem Between.slope_bounds (d : Between M N m) (hu : Full M U) (hv : Full M V)
    (uv : U < V) :
    slope M U V ≤ slope N U V ∧ slope N U V ≤ slope M U V + Real.logb 2 m ∧
    ((∀ x ∈ N, ∃ y ∈ M, x = m • y) → slope N U V = slope M U V + Real.logb 2 m) := by
  have p := sub_pos.mpr (dim_strict uv)
  have b := d.bounds hu hv uv.le
  unfold slope
  have e : (cost M V - cost M U) / (dim V - dim U) + Real.logb 2 m =
      (cost M V - cost M U + Real.logb 2 m * (dim V - dim U)) / (dim V - dim U) := by
    rw [add_div,mul_div_cancel_right₀ _ p.ne']
  rw [e]
  refine ⟨div_le_div_of_nonneg_right b.1 p.le,div_le_div_of_nonneg_right b.2 p.le,fun h => ?_⟩
  have := discrete_sub d.upper
  have c := compare (d.full.mp hu) (d.full.mp hv) uv.le (fun _ => d.full.mpr)
      (inv_pos.mpr (Nat.cast_pos.mpr d.pos)) (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := h x hx.1
        exact ⟨y,hy,by rw [← Nat.cast_smul_eq_nsmul ℝ,proj_smul,
          inv_smul_smul₀ (Nat.cast_pos.mpr d.pos).ne']⟩)
  rw [Real.logb_inv] at c
  congr 1
  exact le_antisymm b.2 (by unfold dim at *; linarith)

theorem endpoints (d : Between M N m) (hu : Full M U) (hv : Full M V) (uv : U < V) :
    lastSlope M U V ≤ lastSlope N U V ∧ firstSlope M U V ≤ firstSlope N U V ∧
    lastSlope N U V ≤ lastSlope M U V + Real.logb 2 m ∧
    firstSlope N U V ≤ firstSlope M U V + Real.logb 2 m ∧
    ((∀ x ∈ N, ∃ y ∈ M, x = m • y) →
      lastSlope N U V = lastSlope M U V + Real.logb 2 m ∧
      firstSlope N U V = firstSlope M U V + Real.logb 2 m) := by
  have := discrete_sub d.upper
  have := d.lattice
  obtain ⟨A,ha,av,ua,ea,ma⟩ := lastSlope_attained hu uv
  obtain ⟨B,hb,bv,ub,eb,mb⟩ := lastSlope_attained (d.full.mp hu) uv
  obtain ⟨C,hc,uc,cv,ec,mc⟩ := firstSlope_attained hv uv
  obtain ⟨D,hd,ud,dv,ed,md⟩ := firstSlope_attained (d.full.mp hv) uv
  have a := d.slope_bounds ha hv av
  have b := d.slope_bounds (d.full.mpr hb) hv bv
  have c := d.slope_bounds hu hc uc
  have k := d.slope_bounds hu (d.full.mpr hd) ud
  specialize ma B (d.full.mpr hb) bv ub
  specialize mb A (d.full.mp ha) av ua
  specialize mc D (d.full.mpr hd) ud dv
  specialize md C (d.full.mp hc) uc cv
  refine ⟨by linarith [a.1],by linarith [k.1],by linarith [b.2.1],by linarith [c.2.1],
    fun h => ⟨by linarith [a.2.2 h,b.2.1],by linarith [k.2.2 h,c.2.1]⟩⟩

theorem mean_bounds (hu : Full M U) (hv : Full M V) (uv : U < V) :
    firstSlope M U V ≤ slope M U V ∧ slope M U V ≤ lastSlope M U V := by
  obtain ⟨_,_,_,_,_,mn⟩ := firstSlope_attained hv uv
  obtain ⟨_,_,_,_,_,mx⟩ := lastSlope_attained hu uv
  exact ⟨mn V hv uv le_rfl,mx U hu uv le_rfl⟩

/-- At every cut the mean test is necessary, whether or not either
projected grade is semistable. -/
theorem mean_necessary (hu : Full M U) (hv : Full M V) (hw : Full M W)
    (uv : U < V) (vw : V < W) (p : lastSlope M U V < firstSlope M V W) :
    slope M U V < slope M V W :=
  ((mean_bounds hu hv uv).2.trans_lt p).trans_le (mean_bounds hv hw vw).1

end Persistence
