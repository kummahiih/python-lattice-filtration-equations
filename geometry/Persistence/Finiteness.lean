import Persistence.Universal

/-!
Bounded sections are finite. Instead of coordinates on an exterior power, descend from
the ambient space. A section extends by one of finitely many basis vectors. Inside
a fixed extension, record the integral normal on a basis of that extension.
-/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} {U V W : Submodule ℝ E}

theorem proj_len (U : Submodule ℝ E) (x : E) : ‖proj U x‖ ≤ ‖x‖ := by
  rw [proj_apply,starProjection_minimal]
  simpa using ciInf_le (f := fun z : U => ‖x - z.val‖)
    ⟨0,fun _ ⟨_,e⟩ => e ▸ norm_nonneg _⟩ (0 : U)

theorem same_kernel {ι : Type} (b : Basis ι ℤ (sect M W))
    (h : Full M U) (_k : Full M V) (hu : U ≤ W)
    {x y : E} (nx : x ∉ U) (n : ι → ℤ)
    (u : ∀ i, proj U (b i) = n i • proj U x)
    (v : ∀ i, proj V (b i) = n i • proj V y) : U ≤ V := by
  apply h.ge.trans
  apply span_le.mpr
  intro z hz
  let a : sect M W := ⟨z,hz.1,hu hz.2⟩
  have both : ∀ t : sect M W, ∃ m : ℤ, proj U t = m • proj U x ∧ proj V t = m • proj V y := by
    intro t
    have mem : t ∈ span ℤ (Set.range b) := b.span_eq.ge trivial
    induction mem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨_,u i,v i⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨i,h₁,h₂⟩ := ha
      obtain ⟨j,h₃,h₄⟩ := hb
      exact ⟨i+j,by simp only [coe_add, map_add,add_smul,h₁,h₂,h₃,h₄, and_self]⟩
    | smul r a _ ha =>
      obtain ⟨i,h₁,h₂⟩ := ha
      exact ⟨r*i,by simp only [coe_smul_of_tower, map_smul,mul_smul,h₁,h₂, and_self]⟩
  obtain ⟨m,hm,hm'⟩ := both a
  have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsAddTorsionFree E := .of_module_rat _
  have zm : m = 0 := (smul_eq_zero.mp (hm.symm.trans (proj_zero.mpr hz.2))).resolve_right
    (mt proj_zero.mp nx)
  exact proj_zero.mp (hm'.trans (by rw [zm,zero_smul]))

theorem finite_hyperplanes [DiscreteTopology M] (hw : Full M W) (B : ℝ) :
    {U : Submodule ℝ E | Full M U ∧ U ≤ W ∧ finrank ℝ W = finrank ℝ U + 1 ∧
      vol M U ≤ B}.Finite := by
  classical
  let S := {U : Submodule ℝ E | Full M U ∧ U ≤ W ∧ finrank ℝ W = finrank ℝ U + 1 ∧
    vol M U ≤ B}
  let b := Module.finBasis ℤ (sect M W)
  choose x g using fun U : S => generator U.2.1 hw U.2.2.1 U.2.2.2.1
  choose n hn using fun (U : S) (i : Fin (finrank ℤ (sect M W))) => (g U).2.2 _ (b i).2
  let limit := fun i => ⌈‖(b i : E)‖ * B / vol M W⌉
  have bound (T : S) (i) : n T i ∈ Set.Icc (-(limit i)) (limit i) := by
    have e := (g T).covolume T.2.1 hw T.2.2.1
    have eq := congrArg norm (hn T i)
    rw [norm_zsmul ℝ,Real.norm_eq_abs] at eq
    have a : |(n T i : ℝ)| ≤ ‖(b i : E)‖ * B / vol M W := by
      apply (le_div_iff₀ hw.vol_pos).mpr
      rw [e,mul_left_comm,mul_comm (vol M T.val),mul_assoc, ← mul_assoc, ← eq]
      exact mul_le_mul (proj_len _ _) T.2.2.2.2 T.2.1.vol_pos.le (norm_nonneg _)
    have z : |n T i| ≤ limit i := by
      have j := a.trans (Int.le_ceil _)
      exact_mod_cast j
    exact abs_le.mp z
  let code := fun T : S => fun i => (⟨n T i,bound T i⟩ : Set.Icc (-(limit i)) (limit i))
  refine Set.finite_coe_iff.mp (Finite.of_injective code ?_)
  intro T R e
  have hn' : n T = n R := funext fun i => congrArg Subtype.val (congrFun e i)
  apply Subtype.ext
  exact le_antisymm
    (same_kernel b T.2.1 R.2.1 T.2.2.1 (g T).2.1 _ (hn T) (y := x R) (hn' ▸ hn R))
    (same_kernel b R.2.1 T.2.1 R.2.2.1 (g R).2.1 _ (hn R) (y := x T) (hn' ▸ hn T))


theorem full_top [DiscreteTopology M] [IsZLattice ℝ M] : Full M ⊤ := by
  have e : sect M ⊤ = M := by ext; simp [sect]
  rw [Full, e, IsZLattice.span_top]

theorem finite_sections [DiscreteTopology M] [IsZLattice ℝ M] (B : ℝ) :
    {U : Submodule ℝ E | Full M U ∧ vol M U ≤ B}.Finite := by
  classical
  let b := Module.finBasis ℤ (sect M ⊤)
  let A (n : ℕ) (c : ℝ) := {U : Submodule ℝ E | Full M U ∧ vol M U ≤ c ∧
    finrank ℝ E ≤ finrank ℝ U + n}
  suffices ∀ n c, (A n c).Finite by
    exact (this (finrank ℝ E) B).subset fun U h => ⟨h.1,h.2,by omega⟩
  intro n
  induction n with
  | zero =>
    intro c
    refine (Set.finite_singleton ⊤).subset ?_
    intro T ht
    have eq := ht.2.2
    exact eq_top_of_finrank_eq (le_antisymm T.finrank_le (by omega))
  | succ n ih =>
    intro c
    let H (W : Submodule ℝ E) := {U : Submodule ℝ E | Full M U ∧ U ≤ W ∧
      finrank ℝ W = finrank ℝ U + 1 ∧ vol M U ≤ c}
    have fin : (⋃ i, ⋃ W ∈ A n (c * ‖(b i : E)‖), H W).Finite := by
      exact Set.finite_iUnion fun i => (ih _).biUnion fun W hw => finite_hyperplanes hw.1 c
    refine (fin.insert ⊤).subset ?_
    intro U hu
    by_cases top : U = ⊤
    · exact Or.inl top
    obtain ⟨i,hi⟩ : ∃ i, (b i : E) ∉ U := by
      by_contra! contra
      have hh := span_basis (full_top (M := M)) b
      exact top (eq_top_iff.mpr (hh.ge.trans (span_le.mpr (Set.range_subset_iff.mpr contra))))
    let T := U ⊔ ℝ ∙ (b i : E)
    have ht : Full M T := hu.1.adjoin (b i).2.1
    have rank : finrank ℝ T = finrank ℝ U + 1 := finrank_sup_span_singleton hi
    have bound : vol M T ≤ c * ‖(b i : E)‖ := by
      obtain ⟨x,g⟩ := generator hu.1 ht le_sup_left rank
      rw [g.covolume hu.1 ht le_sup_left]
      exact mul_le_mul hu.2.1 ((g.minimal (y := (b i : E))
        ⟨(b i).2.1,mem_sup_right (mem_span_singleton_self _)⟩ hi).trans (proj_len _ _))
        (norm_nonneg _) (hu.1.vol_pos.le.trans hu.2.1)
    have eq := hu.2.2
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_biUnion (show T ∈ A n (c * ‖(b i : E)‖) from
      ⟨ht,bound,by omega⟩) ⟨hu.1,le_sup_left,rank,hu.2.1⟩⟩)


theorem full_bot : Full M ⊥ := le_antisymm sect_span_le bot_le

theorem cost_bot [DiscreteTopology M] : cost M ⊥ = 0 := by
  let b := Module.finBasis ℤ (sect M ⊥)
  have he : finrank ℤ (sect M ⊥) = 0 := (full_bot.rank).trans (finrank_bot ℝ E)
  have : IsEmpty (Fin (finrank ℤ (sect M ⊥))) := by rw [he]; infer_instance
  have e := gram_vol full_bot b
  rw [Matrix.det_isEmpty] at e
  have p := (full_bot (M := M)).vol_pos
  rw [cost, show vol M ⊥ = 1 by nlinarith, Real.logb_one]

def slope (M : Submodule ℤ E) (U V : Submodule ℝ E) :=
  (cost M V - cost M U) / (dim V - dim U)

theorem slope_left (h : U < V) (q : ℝ) :
    slope M U V ≤ q ↔ score M V q ≤ score M U q := by
  rw [slope,div_le_iff₀ (sub_pos.mpr (dim_strict h))]
  unfold score
  constructor <;> intro <;> linarith

theorem slope_right (h : U < V) (q : ℝ) :
    q ≤ slope M U V ↔ score M U q ≤ score M V q := by
  rw [slope,le_div_iff₀ (sub_pos.mpr (dim_strict h))]
  unfold score
  constructor <;> intro <;> linarith

theorem finite_better [DiscreteTopology M] [IsZLattice ℝ M] (V : Submodule ℝ E) (t : ℝ) :
    {U : Submodule ℝ E | Full M U ∧ score M U t ≤ score M V t}.Finite := by
  apply (finite_sections (M := M) ((2:ℝ) ^ (score M V t + |t| * dim (⊤ : Submodule ℝ E)))).subset
  rintro T ⟨h,hs⟩
  refine ⟨h,(Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) h.vol_pos).mp ?_⟩
  have e := mul_le_mul (le_abs_self t) (dim_mono (le_top : T ≤ ⊤))
    (show 0 ≤ dim T by unfold dim; positivity) (abs_nonneg t)
  change cost M T ≤ _
  unfold score at *
  linarith

def incoming (M : Submodule ℤ E) (V : Submodule ℝ E) :=
  sSup ((fun U => slope M U V) '' {U | Full M U ∧ U < V})

def outgoing (M : Submodule ℤ E) (V : Submodule ℝ E) :=
  sInf ((fun W => slope M V W) '' {W | Full M W ∧ V < W})

variable [DiscreteTopology M] [IsZLattice ℝ M]

theorem incoming_attained (h : ⊥ < V) :
    ∃ U, Full M U ∧ U < V ∧ slope M U V = incoming M V ∧
      ∀ T, Full M T → T < V → slope M T V ≤ incoming M V := by
  let t := slope M ⊥ V
  let S := {T : Submodule ℝ E | Full M T ∧ T < V ∧ t ≤ slope M T V}
  have fin : S.Finite := (finite_better V t).subset fun T e =>
    ⟨e.1,(slope_right e.2.1 t).mp e.2.2⟩
  obtain ⟨U,hU,best⟩ := Set.exists_max_image S (fun T => slope M T V) fin
    ⟨⊥,full_bot,h,le_rfl⟩
  have mx (T) (ht : Full M T) (lt : T < V) : slope M T V ≤ slope M U V := by
    rcases le_total t (slope M T V) with k|k
    · exact best T ⟨ht,lt,k⟩
    · exact k.trans hU.2.2
  have e : incoming M V = slope M U V := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨U,⟨hU.1,hU.2.1⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,lt⟩,rfl⟩
    exact mx T ht lt
  exact ⟨U,hU.1,hU.2.1,e.symm,by rw [e]; exact mx⟩

theorem outgoing_attained (h : V < ⊤) :
    ∃ W, Full M W ∧ V < W ∧ slope M V W = outgoing M V ∧
      ∀ T, Full M T → V < T → outgoing M V ≤ slope M V T := by
  let t := slope M V ⊤
  let S := {T : Submodule ℝ E | Full M T ∧ V < T ∧ slope M V T ≤ t}
  have fin : S.Finite := (finite_better V t).subset fun T e =>
    ⟨e.1,(slope_left e.2.1 t).mp e.2.2⟩
  obtain ⟨W,hW,best⟩ := Set.exists_min_image S (fun T => slope M V T) fin
    ⟨⊤,full_top,h,le_rfl⟩
  have mn (T) (ht : Full M T) (lt : V < T) : slope M V W ≤ slope M V T := by
    rcases le_total (slope M V T) t with k|k
    · exact best T ⟨ht,lt,k⟩
    · exact hW.2.2.trans k
  have e : outgoing M V = slope M V W := by
    apply IsLeast.csInf_eq
    refine ⟨⟨W,⟨hW.1,hW.2.1⟩,rfl⟩,?_⟩
    rintro _ ⟨T,⟨ht,lt⟩,rfl⟩
    exact mn T ht lt
  exact ⟨W,hW.1,hW.2.1,e.symm,by rw [e]; exact mn⟩


theorem separator (h : Full M V) (lo : ⊥ < V) (hi : V < ⊤) (q : ℝ) :
    Supports M V q ↔ incoming M V ≤ q ∧ q ≤ outgoing M V := by
  obtain ⟨U,hu,uv,e,mx⟩ := incoming_attained (M := M) lo
  obtain ⟨W,hw,vw,f,mn⟩ := outgoing_attained (M := M) hi
  constructor
  · intro s
    rw [← e, ← f]
    exact ⟨(slope_left uv q).mpr (s.2 U hu),(slope_right vw q).mpr (s.2 W hw)⟩
  · rintro ⟨a,b⟩
    refine ⟨h,?_⟩
    intro T ht
    have dn : score M V q ≤ score M (V ⊓ T) q := by
      rcases (inf_le_left : V ⊓ T ≤ V).eq_or_lt with he|lt
      · rw [he]
      exact (slope_left lt q).mp ((mx _ (h.inf ht) lt).trans a)
    have up : score M V q ≤ score M (V ⊔ T) q := by
      rcases (le_sup_left : V ≤ V ⊔ T).eq_or_lt with he|lt
      · rw [← he]
      exact (slope_right lt q).mp (b.trans (mn _ (h.sup ht) lt))
    have rank : dim (V ⊔ T) + dim (V ⊓ T) = dim V + dim T := by
      unfold dim
      exact_mod_cast V.finrank_sup_add_finrank_inf_eq T
    unfold score at *
    linarith [submodular h ht,congrArg (fun z : ℝ => q * z) rank]

theorem vertex_iff (h : Full M V) (lo : ⊥ < V) (hi : V < ⊤) :
    Vertex M V ↔ incoming M V < outgoing M V := by
  constructor
  · rintro ⟨s,t,st,a,b⟩
    exact lt_of_le_of_lt ((separator h lo hi _).mp a).1
      (lt_of_lt_of_le st ((separator h lo hi _).mp b).2)
  · intro gap
    exact ⟨_,_,gap,(separator h lo hi _).mpr ⟨le_rfl,gap.le⟩,
      (separator h lo hi _).mpr ⟨gap.le,le_rfl⟩⟩

theorem faces (v : Vertex M V) (lo : ⊥ < V) (hi : V < ⊤) :
    ∃ U W, Face M U V (incoming M V) ∧ Face M V W (outgoing M V) := by
  obtain ⟨U,hu,uv,e,_⟩ := incoming_attained (M := M) lo
  obtain ⟨W,hw,vw,f,_⟩ := outgoing_attained (M := M) hi
  have h : Full M V := by obtain ⟨_,_,_,s,_⟩ := v; exact s.1
  have gap := (vertex_iff h lo hi).mp v
  have a := (separator h lo hi (incoming M V)).mpr ⟨le_rfl,gap.le⟩
  have b := (separator h lo hi (outgoing M V)).mpr ⟨gap.le,le_rfl⟩
  exact ⟨U,W,⟨uv,⟨hu,fun T ht =>
    ((slope_right uv _).mp e.ge).trans (a.2 T ht)⟩,a⟩,
    ⟨vw,b,⟨hw,fun T ht => ((slope_left vw _).mp f.le).trans (b.2 T ht)⟩⟩⟩

theorem strict_separator (h : Full M V) (lo : ⊥ < V) (hi : V < ⊤) (q : ℝ) :
    Exposes M V q ↔ incoming M V < q ∧ q < outgoing M V := by
  constructor
  · intro x
    obtain ⟨U,hu,uv,e,_⟩ := incoming_attained (M := M) lo
    obtain ⟨W,hw,vw,f,_⟩ := outgoing_attained (M := M) hi
    rw [← e,← f]
    exact ⟨lt_of_not_ge (fun bad => (x.2 U hu uv.ne).not_ge ((slope_right uv _).mp bad)),
      lt_of_not_ge (fun bad => (x.2 W hw vw.ne').not_ge ((slope_left vw _).mp bad))⟩
  · rintro ⟨p,r⟩
    have v := (vertex_iff h lo hi).mpr (p.trans r)
    obtain ⟨U,W,l,s⟩ := faces v lo hi
    exact expose l.right s.left (m := 1) ⟨Nat.one_pos,by simp,le_rfl⟩ (by simpa) r


theorem Between.lattice {N : Submodule ℤ E} [DiscreteTopology N] {m : ℕ}
    (d : Between M N m) : IsZLattice ℝ N := by
  have top : Full N ⊤ := d.full.mp full_top
  have e : sect N ⊤ = N := by ext; simp [sect]
  constructor
  rwa [Full,e] at top

/-- CCXXIX 3.1 directly from the old vertex, with no supplied secants. -/
theorem persistence (v : Vertex M V) (lo : ⊥ < V) (hi : V < ⊤) {m : ℕ} (hm : 0 < m) :
    ((∀ N, Between M N m → Vertex N V) ↔
      ∃ q, ∀ N, Between M N m → Exposes N V q) ∧
    ((∀ N, Between M N m → Vertex N V) ↔ Real.logb 2 m < outgoing M V - incoming M V) ∧
    (∀ q, ((∀ N, Between M N m → Supports N V q) ↔
        incoming M V + Real.logb 2 m ≤ q ∧ q ≤ outgoing M V) ∧
      ((∀ N, Between M N m → Exposes N V q) ↔
        incoming M V + Real.logb 2 m < q ∧ q < outgoing M V)) ∧
    (∃ N, Worst M N V m ∧ incoming N V = incoming M V + Real.logb 2 m ∧
      outgoing N V = outgoing M V) := by
  obtain ⟨U,W,l,r⟩ := faces v lo hi
  obtain ⟨N,d⟩ := worst_exists (M := M) V hm
  have := discrete_sub d.upper
  have := d.toBetween.lattice
  obtain ⟨X,hx,xv,ex,mx⟩ := incoming_attained (M := N) lo
  obtain ⟨Y,hy,vy,ey,mn⟩ := outgoing_attained (M := N) hi
  refine ⟨(universal l r hm).1,(universal l r hm).2,common_prices l r hm,N,d,?_,?_⟩
  · have a := (d.toBetween.bounds (d.toBetween.full.mpr hx) l.right.1 xv.le).2
    have b := l.right.2 X (d.toBetween.full.mpr hx)
    have c := mx U (d.toBetween.full.mp l.left.1) l.lt
    have e := (d.ties l r (incoming M V + Real.logb 2 m)).1
    rw [sub_self,zero_mul,sub_eq_zero] at e
    refine le_antisymm ?_ (((slope_right l.lt _).mpr e.symm.le).trans c)
    rw [← ex,slope_left xv]
    unfold score at *
    linarith
  · have a := (d.toBetween.bounds r.left.1 (d.toBetween.full.mpr hy) vy.le).1
    have b := r.left.2 Y (d.toBetween.full.mpr hy)
    have c := mn W (d.toBetween.full.mp r.right.1) r.lt
    have e := (d.ties l r (outgoing M V)).2
    rw [sub_self,zero_mul,sub_eq_zero] at e
    refine le_antisymm (c.trans ((slope_left r.lt _).mpr e.le)) ?_
    rw [← ey,slope_right vy]
    unfold score at *
    linarith

end Persistence
