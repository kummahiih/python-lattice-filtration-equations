import Persistence.Frame

/-!
CCXXX Lemma 3.1. Compare all integral deletions with the same saturated
section, then apply the sharp frame bound to the original vectors.
-/
noncomputable section
namespace Persistence.Adaptation
open Matrix Submodule Module Finset MeasureTheory
open scoped RealInnerProductSpace Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι] {M : Submodule ℤ E}
    {d : ℕ} {v : ι → E} {U : Submodule ℝ E}

/-- Minimal dependence of rank d, expressed by independence of each
deletion together with the rank of the full family. -/
structure Circuit (M : Submodule ℤ E) (v : ι → E) (d : ℕ) : Prop where
  dim : 1 < d
  size : Fintype.card ι = d + 1
  mem : ∀ i, v i ∈ M
  rank : finrank ℝ (span ℝ (Set.range v)) = d
  independent : ∀ s ∈ univ.powersetCard d,
    LinearIndependent ℝ (fun i : s => v i.val)

theorem Circuit.full (h : Circuit M v d) : Full M (span ℝ (Set.range v)) := by
  apply le_antisymm (span_le.mpr (fun _ hx => hx.2))
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨h.mem i,subset_span (Set.mem_range_self i)⟩

theorem Circuit.dep (h : Circuit M v d) : ¬ LinearIndependent ℝ v := by
  intro hi
  have e := finrank_span_eq_card hi
  rw [h.rank,h.size] at e
  omega

theorem Circuit.nonzero (h : Circuit M v d) (i : ι) : v i ≠ 0 := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.size]; have := h.dim; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have mem : i ∈ (univ : Finset ι).erase j := mem_erase.mpr ⟨hj.symm,mem_univ i⟩
  have hs : (univ : Finset ι).erase j ∈ univ.powersetCard d := by
    rw [mem_powersetCard,card_erase_of_mem (mem_univ _),card_univ,h.size,Nat.add_sub_cancel]
    exact ⟨subset_univ _,rfl⟩
  exact (h.independent _ hs).ne_zero ⟨i,mem⟩

theorem Circuit.positive (h : Circuit M v d) {a : ℝ} (le : ∀ i, ‖v i‖ ≤ a) : 0 < a := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [h.size]; omega)
  exact (norm_pos_iff.mpr (h.nonzero i)).trans_le (le i)

variable [DecidableEq ι]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M]
local instance (S : Submodule ℝ E) : MeasureSpace S := measureSpaceOfInnerProductSpace

/-- An independent integral frame computes at least the squared volume
of its saturated section, with equality precisely for an integral basis. -/
theorem gram_lattice (h : Full M U) (li : LinearIndependent ℝ v)
    (sp : span ℝ (Set.range v) = U) (inside : ∀ i, v i ∈ M) :
    vol M U ^ 2 ≤ (gram ℝ v).det ∧
    (vol M U ^ 2 = (gram ℝ v).det ↔
      ∃ b : Basis ι ℤ (sect M U), ∀ i, (b i : E) = v i) := by
  let N := span ℤ (Set.range v)
  have incl : N ≤ M := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside i)
  have : DiscreteTopology N := discrete_sub incl
  have ss : sect N U = N := inf_eq_left.mpr
    (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact sp.le (subset_span (Set.mem_range_self i))))
  have k : Full N U := by
    rw [Full,ss,span_span_of_tower]
    exact sp
  have calcVol : vol N U ^ 2 = (gram ℝ v).det := by
    let b := (Basis.span (li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq N (sect N U) ss.symm)
    rw [gram_vol k b]
    have eq : (fun i => (b i : E)) = v := by
      funext i
      rw [Basis.map_apply, Basis.span_apply]
      rfl
    rw [eq]
  have lo : vol M U ≤ vol N U := by
    have := h.lattice
    have := k.lattice
    have sub : slice N U ≤ slice M U := fun _ hx => incl hx
    let r := (slice N U).toAddSubgroup.relIndex (slice M U).toAddSubgroup
    have e : vol N U / vol M U = r := ZLattice.covolume_div_covolume_eq_relIndex' _ _ sub
    have pos : 0 < (r : ℝ) := e ▸ div_pos k.vol_pos h.vol_pos
    have pr : 0 < r := by exact_mod_cast pos
    rw [← one_le_div h.vol_pos,e]
    exact_mod_cast pr
  refine ⟨calcVol ▸ pow_le_pow_left₀ h.vol_pos.le lo 2,?_,?_⟩
  · intro eq
    rw [← calcVol, sq_eq_sq₀ h.vol_pos.le k.vol_pos.le] at eq
    have sn : sect M U ≤ N := equal_of_lt_one incl h k (by rw [cost,cost,eq]; norm_num)
    have e : N = sect M U := le_antisymm (by rw [← ss]; exact inf_le_inf incl le_rfl) sn
    refine ⟨(Basis.span (li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ e),?_⟩
    intro i
    rw [Basis.map_apply,Basis.span_apply]
    rfl
  · rintro ⟨b,hb⟩
    rw [gram_vol h b,show (fun i => (b i : E)) = v from funext hb]

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] in
theorem Circuit.deletion_span (h : Circuit M v d) {s : Finset ι} (hs : s ∈ univ.powersetCard d) :
    span ℝ (Set.range (fun i : s => v i.val)) = span ℝ (Set.range v) := by
  apply eq_of_le_of_finrank_eq
  · exact span_mono (by rintro _ ⟨i,rfl⟩; exact Set.mem_range_self i.val)
  rw [finrank_span_eq_card (h.independent s hs), h.rank,Fintype.card_coe,
    (mem_powersetCard.mp hs).2]

theorem Circuit.minor (h : Circuit M v d) (s : Finset ι) (hs : s ∈ univ.powersetCard d) :
    vol M (span ℝ (Set.range v)) ^ 2 ≤ (gram ℝ (fun i : s => v i.val)).det :=
  (gram_lattice h.full (h.independent s hs) (h.deletion_span hs) (fun i => h.mem i.val)).1

theorem Circuit.total (h : Circuit M v d) :
    ((d:ℝ)+1) * vol M (span ℝ (Set.range v)) ^ 2 ≤
      (∑ s ∈ univ.powersetCard d, (gram ℝ (fun i : s => v i.val)).det) := by
  simpa only [sum_const,card_powersetCard, card_univ,h.size,Nat.choose_succ_self_right,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum h.minor

theorem Circuit.pow_bound (h : Circuit M v d) {a : ℝ} (le : ∀ i, ‖v i‖ ≤ a) :
    ((d:ℝ)+1) * vol M (span ℝ (Set.range v)) ^ 2 ≤ (((d:ℝ)+1) * a^2 / d)^d := by
  have hd : 0 < d := lt_trans Nat.zero_lt_one h.dim
  refine h.total.trans ((frame_dependent hd h.size v h.dep).trans ?_)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le i) 2)
  simpa [h.size] using e

def circuitConstant (d : ℕ) : ℝ :=
  Real.logb 2 ((d:ℝ)^d / ((d:ℝ)+1)^(d-1)) / (2*d)

private theorem logarithmic {a V : ℝ} (hd : 0 < d) (ha : 0 < a) (hv : 0 < V) :
    ((d:ℝ)+1) * V ^ 2 ≤ (((d:ℝ)+1) * a^2 / d)^d ↔
      Real.logb 2 V ≤ d * (Real.logb 2 a - circuitConstant d) := by
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,Real.logb_pow,
    Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,circuitConstant,Real.logb_div (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Nat.cast_sub hd]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [mul_sub,mul_sub (d:ℝ) (Real.logb 2 a),mul_comm 2 (d:ℝ),← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (d:ℝ) ≠ 0)]
  constructor <;> intro t <;> linarith

theorem Circuit.log_bound (h : Circuit M v d) {a : ℝ} (le : ∀ i, ‖v i‖ ≤ a) :
    cost M (span ℝ (Set.range v)) ≤ d * (Real.logb 2 a - circuitConstant d) :=
  (logarithmic (lt_trans Nat.zero_lt_one h.dim) (h.positive le) h.full.vol_pos).mp (h.pow_bound le)

theorem Circuit.volume_bound (h : Circuit M v d) {a : ℝ} (le : ∀ i, ‖v i‖ ≤ a) :
    vol M (span ℝ (Set.range v)) ≤ a^d * 2^(-(d:ℝ) * circuitConstant d) := by
  have ha := h.positive le
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) h.full.vol_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    Real.logb_rpow (by norm_num) (by norm_num), neg_mul,← sub_eq_add_neg, ← mul_sub]
  exact h.log_bound le

theorem Circuit.exists_long (h : Circuit M v d) (hs : Normalized M) :
    ∃ i, circuitConstant d ≤ Real.logb 2 ‖v i‖ := by
  have hd : 0 < d := lt_trans Nat.zero_lt_one h.dim
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [h.size]; omega)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => ‖v j‖) univ_nonempty
  have le : ∀ j, ‖v j‖ ≤ ‖v i‖ := fun j => hi j (mem_univ j)
  exact ⟨i, sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((hs.nonneg h.full).trans (h.log_bound le)) (by positivity : (0:ℝ) < d))⟩

theorem circuit_threshold (hd : 0 < d) :
    (((d:ℝ)+1) * (2 ^ circuitConstant d)^2 / d)^d = (d:ℝ)+1 := by
  have e : ((2 : ℝ) ^ circuitConstant d) ^ (2*d) = (d:ℝ)^d / ((d:ℝ)+1)^(d-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),Nat.cast_mul,Nat.cast_ofNat,
      circuitConstant,div_mul_cancel₀ _ (by positivity),Real.rpow_logb (by norm_num)
        (by norm_num) (by positivity)]
  rw [div_pow,mul_pow,← pow_mul,e]
  have q : ((d:ℝ)+1)^d = ((d:ℝ)+1)^(d-1) * ((d:ℝ)+1) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [q]
  field_simp

open Polynomial in
/-- Equality in the frame bound makes the Gram matrix a scaled
orthogonal projection off a single direction. -/
private theorem frame_equal {G : Matrix ι ι ℝ} (hd : 0 < d)
    (size : Fintype.card ι = d+1) (psd : G.PosSemidef) (z : G.det = 0)
    {c : ℝ} (pc : 0 < c) (tr : G.trace = d * c)
    (tot : (∑ s ∈ univ.powersetCard d,
      (G.submatrix (Subtype.val : s → ι) Subtype.val).det) = c^d) :
    ∃ t : ι → ℝ, ∀ j k, G j k = c * ((if j = k then 1 else 0) - t j * t k) := by
  let lam := psd.isHermitian.eigenvalues
  have pos : ∀ i, 0 ≤ lam i := psd.eigenvalues_nonneg
  rw [psd.isHermitian.det_eq_prod_eigenvalues] at z
  simp only [RCLike.ofReal_real_eq_id,id_eq] at z
  obtain ⟨i,hi,zi⟩ := Finset.prod_eq_zero_iff.mp z
  change lam i = 0 at zi
  let J := (univ : Finset ι).erase i
  have card : J.card = d := by rw [card_erase_of_mem hi,card_univ,size,Nat.add_sub_cancel]
  have sum : ∑ j ∈ J, lam j = d * c := by
    have e : G.trace = ∑ j, lam j := psd.isHermitian.trace_eq_sum_eigenvalues
    rw [← sum_erase_add _ _ hi, zi, add_zero] at e
    exact e.symm.trans tr
  have poly : G.charpoly.coeff 1 = (-1)^d * ∏ j ∈ J, lam j := by
    have e : G.charpoly = ∏ j, (X - C (lam j)) := psd.isHermitian.charpoly_eq
    rw [e, ← prod_erase_mul _ _ hi, zi, map_zero, sub_zero, coeff_mul_X _ 0,
        coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [eval_sub,eval_X,eval_C,zero_sub, Finset.prod_neg]
    rw [show (univ.erase i).card = d from card]
  have minors := G.charpoly_coeff_eq_sum_minors d (by omega)
  rw [size,Nat.add_sub_cancel_left,poly,tot] at minors
  have eq := mul_left_cancel₀ (by simp : (-1 : ℝ)^d ≠ 0) minors
  have dn : (d:ℝ) ≠ 0 := by positivity
  have am := Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' J
    (fun _ => (d:ℝ)⁻¹) lam (by intros; positivity)
    (by simp [card,dn]) (fun i _ => pos i)
  rw [Real.finsetProd_rpow _ _ (fun j _ => pos j),eq,Real.pow_rpow_inv_natCast pc.le hd.ne',
    ← mul_sum,sum,inv_mul_cancel_left₀ dn] at am
  have val (j : ι) (hj : j ∈ J) : lam j = c := am.mp rfl j hj (by positivity)
  let A : Matrix ι ι ℝ := psd.isHermitian.eigenvectorUnitary
  have g : G = A * diagonal lam * Aᴴ := psd.isHermitian.spectral_theorem
  have a : A * Aᴴ = 1 := Unitary.coe_mul_star_self psd.isHermitian.eigenvectorUnitary
  refine ⟨fun j => A j i,fun j k => ?_⟩
  have e := congrArg (fun B : Matrix ι ι ℝ => B j k) a
  change (A * Aᴴ) j k = (1 : Matrix ι ι ℝ) j k at e
  rw [Matrix.one_apply, Matrix.mul_apply, ← sum_erase_add _ _ hi] at e
  rw [g, ← e, show Aᴴ i k = A k i by simp, add_sub_cancel_right, Matrix.mul_apply, ← sum_erase_add _ _ hi,
    Matrix.mul_diagonal,zi,mul_zero,zero_mul,add_zero,Finset.mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [Matrix.mul_diagonal,val l hl]
  ring

/-- A centered regular simplex up to independent signs. The common
radius a is free, while the diagonal and off-diagonal entries are fixed
relative to that radius. -/
def SignedSimplex (v : ι → E) (d : ℕ) : Prop :=
  ∃ (a : ℝ) (ε : ι → ℝ), 0 < a ∧ (∀ i, ε i ^ 2 = 1) ∧
    ∀ i j, ⟪v i,v j⟫ = (if i = j then a^2 else -(ε i * ε j * a^2 / d))

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem regular {a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (len : ∀ i, ‖v i‖ = a) (t : ι → ℝ)
    (eq : ∀ j k, gram ℝ v j k =
      (((d:ℝ)+1) * a^2 / d) * ((if j = k then 1 else 0) - t j * t k)) :
    SignedSimplex v d := by
  let r := Real.sqrt ((d:ℝ)+1)
  have rs : r^2 = (d:ℝ)+1 := Real.sq_sqrt (by positivity)
  refine ⟨a, fun i => r*t i, ha, ?_, ?_⟩
  · intro i
    have e := eq i i
    rw [gram_apply,ite_eq_left rfl,real_inner_self_eq_norm_sq,len] at e
    rw [mul_pow,rs]
    field_simp at e
    linarith
  · intro i j
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,len]
    rw [ite_eq_right h,← gram_apply,eq,ite_eq_right h,← rs]
    ring

/-- Conditions for equality expressed independently of the cutoff. -/
def OptimalCircuit (M : Submodule ℤ E) (v : ι → E) (d : ℕ) : Prop :=
  vol M (span ℝ (Set.range v)) = 1 ∧
  (∀ s ∈ univ.powersetCard d, ∃ b : Basis s ℤ (sect M (span ℝ (Set.range v))),
    ∀ i, (b i : E) = v i.val) ∧ SignedSimplex v d

/-- Equality in the normalized length bound. -/
theorem Circuit.rigid (h : Circuit M v d) (hs : Normalized M)
    (le : ∀ i, ‖v i‖ ≤ 2 ^ circuitConstant d) : OptimalCircuit M v d := by
  let U := span ℝ (Set.range v)
  let a := (2 : ℝ) ^ circuitConstant d
  let c := ((d:ℝ)+1) * a^2 / d
  have hd : 0 < d := lt_trans Nat.zero_lt_one h.dim
  have ha : 0 < a := by unfold a; positivity
  have pc : 0 < c := by unfold c; positivity
  have pv : 0 < vol M U := h.full.vol_pos
  have lo : 1 ≤ vol M U := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) pv,Real.logb_one]
    exact hs.nonneg h.full
  have eqvol : vol M U = 1 := by
    have b := h.pow_bound le
    rw [circuit_threshold hd] at b
    change ((d:ℝ)+1) * vol M U ^ 2 ≤ _ at b
    have sq : vol M U ^ 2 ≤ 1 :=
      le_of_mul_le_mul_left (by rw [mul_one]; exact b) (by positivity : 0 < (d:ℝ)+1)
    nlinarith
  have trace : ∑ i, ‖v i‖^2 ≤ ((d:ℝ)+1) * a^2 := by
    simpa [h.size,a] using sum_le_sum (s := univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le i) 2)
  have f := frame_dependent hd h.size v h.dep
  have g : ((∑ i, ‖v i‖^2) / d)^d ≤ c^d := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right trace (by positivity)) _
  have low := h.total
  rw [eqvol,sq,one_mul,mul_one,← circuit_threshold hd] at low
  have total := le_antisymm (f.trans g) low
  have eq := le_antisymm g (low.trans f)
  rw [pow_left_inj₀ (by positivity) pc.le hd.ne'] at eq
  have te : ∑ i, ‖v i‖^2 = ((d:ℝ)+1)*a^2 :=
    (div_left_inj' (by positivity : (d:ℝ) ≠ 0)).mp eq
  have len (i : ι) : ‖v i‖ = a := by
    have same : ∑ j, ‖v j‖^2 = ∑ _j : ι, a^2 := by simpa [h.size] using te
    have he := (sum_eq_sum_iff_of_le (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (le j) 2)).mp same i (mem_univ i)
    exact (sq_eq_sq₀ (norm_nonneg _) ha.le).mp he
  refine ⟨eqvol,?_,?_⟩
  · intro s hmem
    apply (gram_lattice h.full (h.independent s hmem) (h.deletion_span hmem)
      (fun i => h.mem i.val)).2.mp
    apply (sum_eq_sum_iff_of_le h.minor).mp _ s hmem
    rw [total,circuit_threshold hd,sum_const,card_powersetCard,card_univ,h.size,
      Nat.choose_succ_self_right,nsmul_eq_mul,eqvol]
    simp
  · have tr : (gram ℝ v).trace = d*c := by
      simp only [Matrix.trace,diag_apply,gram_apply,real_inner_self_eq_norm_sq,te,c]
      field_simp
    have z : (gram ℝ v).det = 0 := by
      by_contra nz
      exact h.dep (linearIndependent_of_det_gram_ne_zero nz)
    obtain ⟨t,et⟩ := frame_equal hd h.size (posSemidef_gram ℝ v) z pc tr total
    exact regular hd ha len t et

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem simplex_det {ε : ι → ℝ} {a : ℝ} (hd : 0 < d) (size : Fintype.card ι = d)
    (sgn : ∀ i, ε i ^ 2 = 1)
    (dot : ∀ i j, ⟪v i,v j⟫ = (if i = j then a^2 else -(ε i * ε j * a^2 / d))) :
    (gram ℝ v).det = (((d:ℝ)+1) * a^2 / d)^d / ((d:ℝ)+1) := by
  let u := fun i => -ε i / ((d:ℝ)+1)
  have mat : gram ℝ v = (((d:ℝ)+1) * a^2 / d) •
      (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit ε) := by
    ext i j
    simp only [gram_apply,dot,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,
      Matrix.mul_apply,Fintype.sum_unique,replicateCol_apply,replicateRow_apply,smul_eq_mul,u]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      field_simp
      nlinarith [congrArg (fun r : ℝ => r*a^2) (sgn i)]
    rw [ite_eq_right h,ite_eq_right h]
    field_simp
    ring
  have du : ε ⬝ᵥ u = -(d:ℝ) / ((d:ℝ)+1) := by
    have same : ∀ i, ε i * u i = -1 / ((d:ℝ)+1) := by
      intro i
      rw [show u i = _ from rfl, ← mul_div_assoc,mul_neg,← sq,sgn]
    simp only [dotProduct,same,sum_const,card_univ,size,nsmul_eq_mul]
    ring
  rw [mat,Matrix.det_smul,Matrix.det_one_add_replicateCol_mul_replicateRow,size,du]
  field_simp
  ring

/-- Conversely the volume, deletion bases and simplex shape fix all
the lengths, with no supplied scale factor. -/
theorem Circuit.of_optimal (h : Circuit M v d) (opt : OptimalCircuit M v d) :
    ∀ i, ‖v i‖ = 2 ^ circuitConstant d := by
  obtain ⟨eqv,bases,a,ε,pa,sgn,form⟩ := opt
  have hd : 0 < d := lt_trans Nat.zero_lt_one h.dim
  have e : (((d:ℝ)+1) * a^2 / d)^d = (d:ℝ)+1 := by
    have ex : (univ.powersetCard d : Finset (Finset ι)).Nonempty :=
      card_pos.mp (by rw [card_powersetCard,card_univ,h.size,Nat.choose_succ_self_right]; omega)
    obtain ⟨s,hs⟩ := ex
    have size : Fintype.card s = d := by rw [Fintype.card_coe,(mem_powersetCard.mp hs).2]
    have det := simplex_det (v := fun i : s => v i.val) (ε := fun i : s => ε i.val)
      (a := a) hd size (fun i => sgn i.val)
      (by intro i j; simpa only [Subtype.val_inj] using form i.val j.val)
    have eq := (gram_lattice h.full (h.independent s hs) (h.deletion_span hs)
      (fun i => h.mem i.val)).2.mpr (bases s hs)
    rw [eqv,one_pow,det,eq_div_iff (by positivity),one_mul] at eq
    exact eq.symm
  have e' := e.trans (circuit_threshold hd).symm
  rw [pow_left_inj₀ (by positivity) (by positivity) hd.ne',
    div_left_inj' (by positivity : (d:ℝ) ≠ 0)] at e'
  have ea := mul_left_cancel₀ (by positivity : (d:ℝ)+1 ≠ 0) e'
  intro i
  have q := form i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl,ea] at q
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp q

/-- Equality in the bound for maximum log length, stated as an upper
bound since a matching lower bound is automatic by `exists_long`. -/
theorem Circuit.equality (h : Circuit M v d) (hs : Normalized M) :
    (∀ i, ‖v i‖ ≤ 2 ^ circuitConstant d) ↔ OptimalCircuit M v d :=
  ⟨h.rigid hs, fun opt i => (h.of_optimal opt i).le⟩

theorem Circuit.max_log_eq (h : Circuit M v d) (hs : Normalized M) :
    IsGreatest (Set.range fun i => Real.logb 2 ‖v i‖) (circuitConstant d) ↔
      OptimalCircuit M v d := by
  constructor
  · intro greatest
    apply h.rigid hs
    intro i
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
      (norm_pos_iff.mpr (h.nonzero i)) (by positivity),Real.logb_rpow (by norm_num) (by norm_num)]
    exact greatest.2 (Set.mem_range_self i)
  · intro opt
    have e (i : ι) : Real.logb 2 ‖v i‖ = circuitConstant d := by
      rw [h.of_optimal opt,Real.logb_rpow (by norm_num) (by norm_num)]
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [h.size]; omega)
    exact ⟨⟨i,e i⟩,by rintro _ ⟨j,rfl⟩; exact (e j).le⟩

end Persistence.Adaptation
