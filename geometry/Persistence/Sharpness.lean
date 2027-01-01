import Persistence.Circuit
import Persistence.Semistable
import Persistence.Triangle

/-! Regular simplex witnesses for the sharp costs in CCXXX §5. -/
noncomputable section
namespace Persistence.Adaptation.Simplex
open Module Submodule Finset
open scoped RealInnerProductSpace
variable {d : ℕ}

abbrev I (d : ℕ) := Fin (d+1)
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (I d)
def radius (d : ℕ) : ℝ := 2 ^ circuitConstant d
def side (d : ℕ) : ℝ := ((d:ℝ)+1) * radius d ^ 2 / d

def axis (i : I d) : Ambient d := EuclideanSpace.single i 1
def ones (d : ℕ) := ∑ i : I d, axis i
def point (i : I d) : Ambient d :=
  Real.sqrt (side d) • (axis i - ((d:ℝ)+1)⁻¹ • ones d)

def space (d : ℕ) := span ℝ (Set.range (@point d))
def vertex (i : I d) : space d := ⟨point i,subset_span (Set.mem_range_self i)⟩
def lattice (d : ℕ) := span ℤ (Set.range (@vertex d))

theorem center : ∑ i : I d, vertex i = 0 := by
  apply (space d).injective_subtype
  rw [map_sum,map_zero]
  change ∑ i : I d, point i = 0
  unfold point
  rw [← Finset.smul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add,Nat.cast_one,smul_inv_smul₀ (by positivity)]
  simp [ones]

theorem spans : span ℝ (Set.range (@vertex d)) = ⊤ := by
  apply map_injective_of_injective (space d).injective_subtype
  rw [map_subtype_top,map_span,← Set.range_comp]
  rfl

theorem integral (i : I d) : vertex i ∈ lattice d := subset_span (Set.mem_range_self i)

theorem deletion (j : I d) :
    span ℤ (Set.range (fun i : (univ.erase j) => vertex i.val)) = lattice d := by
  let L := span ℤ (Set.range (fun i : (univ.erase j) => vertex i.val))
  have mem (i : I d) (hi : i ∈ univ.erase j) : vertex i ∈ L :=
    subset_span ⟨⟨i,hi⟩,rfl⟩
  apply le_antisymm (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact integral i.val))
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  by_cases e : i = j
  · subst i
    have r := (sum_erase_add univ vertex (mem_univ j)).trans center
    rw [eq_neg_of_add_eq_zero_right r]
    exact L.neg_mem (L.sum_mem mem)
  exact mem i (mem_erase.mpr ⟨e,mem_univ _⟩)

theorem span_deletion (j : I d) :
    span ℝ (Set.range (fun i : (univ.erase j) => vertex i.val)) = ⊤ := by
  rw [← span_span_of_tower ℤ ℝ, deletion, lattice, span_span_of_tower, spans]

theorem axis_dot (i j : I d) : ⟪axis i,axis j⟫ = if i = j then 1 else 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

variable [NeZero d]

theorem radius_pos (d : ℕ) : 0 < radius d := by unfold radius; positivity
theorem side_pos (d : ℕ) [NeZero d] : 0 < side d := by
  have := radius_pos d
  have := NeZero.pos d
  unfold side
  have pd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  positivity

theorem dot (i j : I d) :
    ⟪vertex i,vertex j⟫ = (if i = j then radius d ^ 2 else -(radius d ^ 2 / d)) := by
  have ao (i : I d) : ⟪axis i,ones d⟫ = 1 := by simp [ones,inner_sum,axis_dot]
  have oa (i : I d) : ⟪ones d,axis i⟫ = 1 := (real_inner_comm _ _).trans (ao i)
  have oo : ⟪ones d,ones d⟫ = (d:ℝ)+1 := by
    conv_lhs => lhs; unfold ones
    simp [sum_inner,ao,I]
  change ⟪point i,point j⟫ = _
  rw [point,point,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
      Real.sq_sqrt (side_pos _).le,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      axis_dot,ao,oa,oo]
  unfold side
  have pd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  split_ifs <;> field_simp <;> ring

theorem minor {s : Finset (I d)} (hs : s.card = d) :
    (Matrix.gram ℝ (fun i : s => vertex i.val)).det = 1 := by
  rw [simplex_det (NeZero.pos d) (by rwa [Fintype.card_coe])
      (ε := fun _ => 1) (a := radius d) (by simp) (by
        intro i j
        simpa only [one_mul,Subtype.val_inj] using dot i.val j.val)]
  exact (div_eq_one_iff_eq (by positivity)).mpr (circuit_threshold (NeZero.pos d))

theorem independent {s : Finset (I d)} (hs : s.card = d) :
    LinearIndependent ℝ (fun i : s => vertex i.val) :=
  Matrix.linearIndependent_of_det_gram_ne_zero (by rw [minor hs]; exact one_ne_zero)

omit [NeZero d] in
theorem erase_card (j : I d) : (univ.erase j).card = d := by simp [I]

theorem dimension (d : ℕ) [NeZero d] : finrank ℝ (space d) = d := by
  have e := finrank_span_eq_card (independent (erase_card (0 : I d)))
  rwa [span_deletion,finrank_top,Fintype.card_coe,erase_card] at e

instance : DiscreteTopology (lattice d) := by
  let j := (0 : I d)
  let b := Basis.mk (independent (erase_card j)) (span_deletion j).ge
  have eq : span ℤ (Set.range b) = lattice d := by rw [Basis.coe_mk, deletion]
  rw [← eq]
  infer_instance

instance : IsZLattice ℝ (lattice d) where
  span_top := by rw [lattice,span_span_of_tower,spans]

theorem volume_one (d : ℕ) [NeZero d] : vol (lattice d) ⊤ = 1 := by
  let j := (0 : I d)
  let u := fun i : (univ.erase j) => vertex i.val
  have eq : span ℤ (Set.range u) = sect (lattice d) ⊤ := by
    rw [deletion]
    exact Eq.symm (inf_eq_left.mpr (fun x _ => (show x ∈ (⊤ : Submodule ℝ (space d)) from trivial)))
  let b := (Basis.span ((independent (erase_card j)).restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ eq)
  have e := gram_vol full_top b
  have be : (fun i => (b i : space d)) = u := by
    funext i
    rw [Basis.map_apply,Basis.span_apply]
    rfl
  rw [be, minor (erase_card j)] at e
  nlinarith [(full_top (M := lattice d)).vol_pos]

section Image
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {U : Submodule ℝ E}

private theorem image_cost (h : Full M U) (f : E →ₗ[ℝ] E)
    (iso : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) (pres : ∀ x ∈ M, f x ∈ M) :
    Full M (U.map f) ∧ cost M (U.map f) ≤ cost M U := by
  classical
  let b := Module.Free.chooseBasis ℤ (sect M U)
  let v := fun i => f (b i)
  have sp : span ℝ (Set.range v) = U.map f := by
    refine Eq.trans ?_ (congrArg (Submodule.map f) (span_basis h b))
    rw [map_span,← Set.range_comp]
    rfl
  have mem : ∀ i, v i ∈ M := fun i => pres _ (b i).2.1
  have k : Full M (U.map f) := by
    refine le_antisymm sect_span_le (sp.ge.trans (span_le.mpr ?_))
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨mem i,sp.le (subset_span (Set.mem_range_self i))⟩
  have g : (Matrix.gram ℝ v).det = vol M U ^ 2 := by
    rw [gram_vol h b]
    congr 1
    exact Matrix.ext fun i j => iso _ _
  have li : LinearIndependent ℝ v := Matrix.linearIndependent_of_det_gram_ne_zero
    (by rw [g]; exact pow_ne_zero _ h.vol_pos.ne')
  have lo := (gram_lattice k li sp mem).1
  rw [g,pow_le_pow_iff_left₀ k.vol_pos.le h.vol_pos.le (by decide : 2 ≠ 0)] at lo
  exact ⟨k,(Real.logb_le_logb (by norm_num : (1:ℝ) < 2) k.vol_pos h.vol_pos).mpr lo⟩

/-- The largest minimizer at price zero is stable under every
inner-product preserving map carrying the lattice into itself. -/
theorem invariant_min [IsZLattice ℝ M] :
    ∃ U, Full M U ∧ (∀ V, Full M V → cost M U ≤ cost M V) ∧
      ∀ f : E →ₗ[ℝ] E, (∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) →
        (∀ x ∈ M, f x ∈ M) → ∀ x ∈ U, f x ∈ U := by
  obtain ⟨U,hu,maximal⟩ := maximal_inside (M := M) full_bot (le_top) 0
  have best : ∀ V, Full M V → cost M U ≤ cost M V := fun V hv => by
    simpa [score] using hu.best V hv bot_le le_top
  refine ⟨U,hu.full,best,?_⟩
  intro f iso pres x hx
  obtain ⟨k,b⟩ := image_cost hu.full f iso pres
  have eq : U = U ⊔ U.map f := by
    apply (show U ≤ U ⊔ U.map f from le_sup_left).eq_or_lt.resolve_right
    intro lt
    have e : cost M U < cost M (U ⊔ U.map f) := by
      simpa [score] using maximal _ (hu.full.sup k) lt le_top
    linarith [submodular hu.full k,best _ (hu.full.inf k)]
  exact (le_sup_right.trans eq.ge : U.map f ≤ U) ⟨x,hx,rfl⟩
end Image

def transposition (i j : I d) : space d →ₗ[ℝ] space d where
  toFun x := x - (⟪vertex i - vertex j,x⟫ / side d) • (vertex i - vertex j)
  map_add' x y := by rw [inner_add_right,add_div,add_smul]; abel
  map_smul' a x := by rw [real_inner_smul_right,mul_div_assoc, RingHom.id_apply,
    smul_sub a x,smul_smul]

private theorem reflection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x y : E) {c : ℝ} (pos : 0 < c) (dd : ⟪u,u⟫ = 2*c) :
    ⟪x - (⟪u,x⟫ / c) • u,y - (⟪u,y⟫ / c) • u⟫ = ⟪x,y⟫ := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm u x,dd]
  field_simp
  ring

theorem swap_isometry {i j : I d} (ij : i ≠ j) (x y : space d) :
    ⟪transposition i j x,transposition i j y⟫ = ⟪x,y⟫ := by
  have dd : ⟪vertex i - vertex j,vertex i - vertex j⟫ = 2*side d := by
    simp only [inner_sub_left,inner_sub_right,dot,ite_true,ite_eq_right ij,ite_eq_right ij.symm]
    have := NeZero.pos d
    unfold side
    field_simp
    ring
  exact reflection _ _ _ (side_pos d) dd

theorem swap_vertex {i j : I d} (ij : i ≠ j) (k : I d) :
    transposition i j (vertex k) = vertex (Equiv.swap i j k) := by
  have pos := side_pos d
  have ratio : radius d ^ 2 + radius d ^ 2 / d = side d := by
    have := NeZero.pos d
    unfold side
    field_simp
  change vertex k - (⟪vertex i - vertex j,vertex k⟫ / side d) • (vertex i - vertex j) = _
  rw [inner_sub_left,dot,dot]
  by_cases a : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_right ij.symm,sub_neg_eq_add,ratio,div_self pos.ne',
      one_smul,Equiv.swap_apply_left]
    abel
  by_cases b : k = j
  · subst k
    rw [ite_eq_right ij,ite_eq_left rfl,show -(radius d ^ 2 / d) - radius d ^ 2 = -side d by
      linarith, neg_div,div_self pos.ne',neg_one_smul,Equiv.swap_apply_right]
    abel
  rw [ite_eq_right (Ne.symm a),ite_eq_right (Ne.symm b),sub_self,zero_div,zero_smul,sub_zero,
      Equiv.swap_apply_of_ne_of_ne a b]

theorem swap_preserves {i j : I d} (ij : i ≠ j) :
    ∀ x ∈ lattice d, transposition i j x ∈ lattice d := by
  have inc : lattice d ≤ (lattice d).comap ((transposition i j).restrictScalars ℤ) := by
    refine span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    change transposition i j (vertex k) ∈ lattice d
    rw [swap_vertex ij]
    exact integral _
  exact fun _ h => inc h


omit [NeZero d] in
theorem detect {x : space d} (nx : x ≠ 0) :
    ∃ i j : I d, ⟪vertex i - vertex j,x⟫ ≠ 0 := by
  by_contra! h
  have zero (i : I d) : ⟪vertex i,x⟫ = 0 := by
    have e : ∑ j : I d, ⟪vertex j,x⟫ = ∑ _j : I d, ⟪vertex i,x⟫ :=
      sum_congr rfl fun j _ => sub_eq_zero.mp (by rw [← inner_sub_left]; exact h j i)
    rw [← sum_inner,center,inner_zero_left,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)
  have ex : x ∈ span ℝ (Set.range (@vertex d)) := by rw [spans]; exact trivial
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp ex
  apply nx
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  calc
    ⟪x,x⟫ = ⟪∑ i, c i • vertex i,x⟫ := by rw [hc]
    _ = 0 := by
      rw [sum_inner]
      apply sum_eq_zero
      intro i _
      exact (real_inner_smul_left (vertex i) x (c i)).trans (by rw [zero i,mul_zero])

theorem irreducible {U : Submodule ℝ (space d)}
    (inv : ∀ i j : I d, i ≠ j → ∀ x ∈ U, transposition i j x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases z : U = ⊥
  · exact Or.inl z
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨i,j,dot⟩ := detect nx
  have ij : i ≠ j := by rintro rfl; simp at dot
  have diff : vertex i - vertex j ∈ U := by
    let r := ⟪vertex i - vertex j,x⟫ / side d
    have pr : r ≠ 0 := div_ne_zero dot (side_pos d).ne'
    have h : x - (x - r • (vertex i - vertex j)) ∈ U := U.sub_mem hx (inv i j ij x hx)
    rw [sub_sub_cancel] at h
    exact (U.smul_mem_iff pr).mp h
  have all (k : I d) : vertex i - vertex k ∈ U := by
    by_cases ki : k = i
    · rw [ki,sub_self]; exact U.zero_mem
    by_cases kj : k = j
    · rw [kj]; exact diff
    have h := inv j k (Ne.symm kj) _ diff
    rwa [map_sub,swap_vertex (Ne.symm kj),swap_vertex (Ne.symm kj),
      Equiv.swap_apply_of_ne_of_ne ij (Ne.symm ki),Equiv.swap_apply_left] at h
  have vi : vertex i ∈ U := by
    have e := U.sum_mem (t := univ) (fun k _ => all k)
    rw [sum_sub_distrib,center,sub_zero,sum_const,card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ] at e
    exact (U.smul_mem_iff (by positivity : ((d+1:ℕ):ℝ) ≠ 0)).mp e
  apply eq_top_iff.mpr
  rw [← spans]
  refine span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  have e := U.sub_mem vi (all k)
  rw [sub_sub_cancel] at e
  exact e

theorem normalized (d : ℕ) [NeZero d] : Normalized (lattice d) := by
  have unit : cost (lattice d) ⊤ = 0 := by rw [cost,volume_one,Real.logb_one]
  obtain ⟨U,_,best,stable⟩ := invariant_min (M := lattice d)
  have eq : cost (lattice d) U = 0 := by
    rcases irreducible (U := U) (fun i j ne => stable _ (swap_isometry ne) (swap_preserves ne))
      with e | e
    · rw [e,(bot_cost (M := lattice d)).2]
    · rw [e,unit]
  exact ⟨unit,fun h => eq ▸ best _ h⟩

def line (i : I d) := ℝ ∙ vertex i

theorem length (i : I d) : ‖vertex i‖ = radius d := by
  apply (sq_eq_sq₀ (norm_nonneg _) (radius_pos _).le).mp
  rw [← real_inner_self_eq_norm_sq,dot,ite_eq_left rfl]

theorem nonzero (i : I d) : vertex i ≠ 0 :=
  norm_ne_zero_iff.mp ((length i).trans_ne (radius_pos _).ne')

theorem diff_dot (i j k : I d) :
    ⟪vertex i - vertex j,vertex k⟫ =
      (if k = i then side d else 0) - (if k = j then side d else 0) := by
  have ratio : radius d ^ 2 + radius d ^ 2 / d = side d := by
    have := NeZero.pos d
    unfold side
    field_simp
  rw [inner_sub_left,real_inner_comm (vertex k) (vertex i),real_inner_comm (vertex k) (vertex j),dot,dot]
  split_ifs <;> linarith

theorem primitive (i : I d) (y : space d) (hy : y ∈ sect (lattice d) (line i)) :
    ∃ n : ℤ, y = n • vertex i := by
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℤ).mp
    (show y ∈ span ℤ (Set.range (@vertex d)) from hy.1)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (show y ∈ ℝ ∙ vertex i from hy.2)
  have : Nontrivial (I d) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; have := NeZero.pos d; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have e : a * side d = ((c i : ℝ) - (c j : ℝ)) * side d := by
    calc
      _ = ⟪vertex i - vertex j,a • vertex i⟫ := by
        exact (real_inner_smul_right (vertex i - vertex j) (vertex i) a |>.trans
          (by rw [diff_dot,ite_eq_left rfl,ite_eq_right hj.symm,sub_zero])).symm
      _ = ⟪vertex i - vertex j,∑ k, c k • vertex k⟫ := by rw [ha,hc]
      _ = ∑ k, (c k : ℝ) * ((if k = i then side d else 0) -
            (if k = j then side d else 0)) := by
        rw [inner_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact (real_inner_smul_right (vertex i - vertex j) (vertex k) (c k : ℝ)).trans
          (by rw [diff_dot])
      _ = _ := by simp [mul_sub,sum_sub_distrib,sub_mul]
  have ea := mul_right_cancel₀ (side_pos d).ne' e
  exact ⟨c i - c j,by rw [← ha,← Int.cast_smul_eq_zsmul ℝ,Int.cast_sub,ea]⟩

theorem line_cost (i : I d) : Full (lattice d) (line i) ∧
    cost (lattice d) (line i) = circuitConstant d := by
  have a := (full_bot (M := lattice d)).adjoin (integral i)
  rw [bot_sup_eq] at a
  refine ⟨a,?_⟩
  have bottom (z : space d) : proj ⊥ z = z := by rw [proj_apply]; simp
  have g : Generates (lattice d) ⊥ (line i) (vertex i) := by
    refine ⟨⟨integral i,mem_span_singleton_self _⟩,nonzero i,?_⟩
    intro y hy
    rw [bottom,bottom]
    exact primitive i y hy
  have c := g.increment full_bot a bot_le
  rwa [(bot_cost (M := lattice d)).2,sub_zero,bottom,length,radius,
    Real.logb_rpow (by norm_num) (by norm_num)] at c

theorem distinct (hd : 1 < d) {i j : I d} (ij : i ≠ j) : line i ⊓ line j = ⊥ := by
  apply disjoint_iff.mp
  apply (disjoint_span_singleton' (nonzero j)).mpr
  intro h
  obtain ⟨a,ha⟩ := mem_span_singleton.mp h
  have c : ({i,j} : Finset (I d)).card < (univ : Finset (I d)).card :=
    by rw [card_pair ij,card_univ,Fintype.card_fin]; omega
  obtain ⟨k,_,notmem⟩ := exists_mem_notMem_of_card_lt_card c
  simp at notmem
  have e := real_inner_smul_right (vertex j - vertex k) (vertex i) a
  rw [ha,diff_dot,diff_dot,ite_eq_left rfl,ite_eq_right (Ne.symm notmem.2),ite_eq_right ij,
    ite_eq_right (Ne.symm notmem.1),sub_zero,sub_zero,mul_zero] at e
  exact (side_pos d).ne' e

theorem adapted_deletion (j : I d) :
    Adapted (fun i : univ.erase j => line i.val) := by
  let b := Basis.mk (independent (erase_card j)) (span_deletion j).ge
  refine ⟨_,b,fun i => {i},?_⟩
  intro i
  rw [Set.image_singleton,Basis.mk_apply]
  rfl

theorem not_adapted (hd : 1 < d) : ¬Adapted (@line d) := by
  intro h
  let j := (0 : I d)
  let J := (↑(univ.erase j) : Set (I d))
  have a : meet (@line d) {j} = line j := by simp [meet]
  have b : join (@line d) J = ⊤ := by
    apply eq_top_iff.mpr
    rw [← span_deletion j]
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (le_iSup₂_of_le i.val (show i.val ∈ J from i.property) le_rfl :
      line i.val ≤ join (@line d) J) (mem_span_singleton_self _)
  have c : join (fun i => line j ⊓ line i) J = ⊥ := by
    apply eq_bot_iff.mpr
    apply iSup₂_le
    exact fun i hi => (distinct hd (Ne.symm (mem_erase.mp hi).1)).le
  have test := (identities (@line d) h {j} J).1
  rw [a,b,inf_top_eq,c] at test
  exact nonzero j (span_singleton_eq_bot.mp test)

theorem not_integrally_adapted (hd : 1 < d) :
    ¬Adapted (fun i : I d => inside (lattice d) (line i)) := by
  intro h
  have q := (lattice_iff (lattice d) (@line d)
    (fun i => rational_iff.mpr (line_cost i).1)).mp h
  exact not_adapted hd ((field_iff _).mpr q.1)

theorem deletion_basis (j : I d) :
    ∃ b : Basis (univ.erase j) ℤ (lattice d), ∀ i, (b i : space d) = vertex i.val := by
  refine ⟨(Basis.span ((independent (erase_card j)).restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ (deletion j)),?_⟩
  intro i
  rw [Basis.map_apply,Basis.span_apply]
  rfl

theorem adapted_integral_deletion (j : I d) :
    Adapted (fun i : univ.erase j => inside (lattice d) (line i.val)) := by
  obtain ⟨b,hb⟩ := deletion_basis j
  refine ⟨_,b,fun i => {i},?_⟩
  intro i
  rw [Set.image_singleton]
  apply le_antisymm _ ((span_singleton_le_iff_mem _ _).mpr ?_)
  · intro y hy
    obtain ⟨n,eq⟩ := primitive i.val y.val ⟨y.2,hy⟩
    refine mem_span_singleton.mpr ⟨n,Subtype.ext ?_⟩
    change n • (b i).val = y.val
    rw [hb,← eq]
  · change (b i).val ∈ line i.val
    rw [hb]
    exact mem_span_singleton_self _

/-- All d-element deletions are integral bases, although the d+1
lines are not simultaneously adapted even over the reals. -/
theorem sharp (hd : 1 < d) :
    finrank ℝ (space d) = d ∧ Normalized (lattice d) ∧
    (∀ i : I d, Full (lattice d) (line i) ∧ cost (lattice d) (line i) = circuitConstant d) ∧
    (∀ j : I d, Adapted (fun i : univ.erase j => line i.val)) ∧
    (∀ j : I d, Adapted (fun i : univ.erase j => inside (lattice d) (line i.val))) ∧
    ¬Adapted (@line d) ∧ ¬Adapted (fun i : I d => inside (lattice d) (line i)) :=
  ⟨dimension d, normalized d, line_cost, adapted_deletion, adapted_integral_deletion,
    not_adapted hd, not_integrally_adapted hd⟩

theorem sharp_three :
    finrank ℝ (space 2) = 2 ∧ Normalized (lattice 2) ∧
    (∀ i : Fin 3, Full (lattice 2) (line i) ∧ cost (lattice 2) (line i) = cTwo) ∧
    ¬Adapted (@line 2) ∧ ¬Adapted (fun i : I 2 => inside (lattice 2) (line i)) := by
  have e : circuitConstant 2 = cTwo := by norm_num [circuitConstant,cTwo]
  rw [← e]
  exact ⟨dimension 2,normalized 2,line_cost,not_adapted (by decide),not_integrally_adapted (by decide)⟩

theorem sharp_four :
    finrank ℝ (space 3) = 3 ∧ Normalized (lattice 3) ∧
    (∀ i : Fin 4, Full (lattice 3) (line i) ∧ cost (lattice 3) (line i) = cThree) ∧
    (∀ j : I 3, Adapted (fun i : univ.erase j => line i.val)) ∧
    (∀ j : I 3, Adapted (fun i : univ.erase j => inside (lattice 3) (line i.val))) ∧
    ¬Adapted (@line 3) ∧ ¬Adapted (fun i : I 3 => inside (lattice 3) (line i)) := by
  have e : circuitConstant 3 = cThree := by norm_num [circuitConstant,cThree]
  rw [← e]
  exact sharp (by decide)

/-- The factor on the orthogonal projection off the all-ones vector
is exactly the normalization of CCXXX §3. -/
theorem normalization (d : ℕ) [NeZero d] :
    Real.sqrt (side d) = ((d:ℝ)+1) ^ (1 / (2*d : ℝ)) := by
  have hd := NeZero.pos d
  apply (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity)
    (by positivity : 2*d ≠ 0)).mp
  rw [pow_mul,Real.sq_sqrt (side_pos _).le]
  conv_rhs => rw [← Real.rpow_natCast]
  rw [
      ← Real.rpow_mul (by positivity),Nat.cast_mul,Nat.cast_ofNat,
      div_mul_cancel₀ _ (by positivity),Real.rpow_one]
  exact circuit_threshold hd

theorem circuit (hd : 1 < d) : Circuit (lattice d) (@vertex d) d := by
  refine ⟨hd,Fintype.card_fin _,integral,?_,fun _ hs => independent (mem_powersetCard.mp hs).2⟩
  rw [spans,finrank_top,dimension]

theorem optimal (hd : 1 < d) : OptimalCircuit (lattice d) (@vertex d) d :=
  (circuit hd).rigid (normalized d) (fun i => (length i).le)

end Persistence.Adaptation.Simplex
