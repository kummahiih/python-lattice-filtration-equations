import Persistence.Circuit
import Persistence.Duality
import Persistence.Triangle

/-! CCXXX §3. Independence and matching of the short primal and dual
directions, with one representative for each distinct line. -/
noncomputable section
namespace Persistence.ShortLines
open Module Submodule Finset Adaptation
open scoped RealInnerProductSpace
variable {δ : ℝ} {r : ℕ}

private theorem radius_step (j : ℕ) (hj : 0 < j) :
    (j:ℝ) * circuitConstant j ≤ (↑(j+1:ℕ) : ℝ) * circuitConstant (j+1) := by
  have e : (j:ℝ)^j / ((j:ℝ)+1)^(j-1) ≤
      ((j:ℝ)+1)^(j+1) / (((j:ℝ)+1)+1)^((j+1)-1) := by
    rw [Nat.add_sub_cancel,div_le_div_iff₀ (by positivity) (by positivity),
      ← mul_pow,← pow_add,show j + 1 + (j-1) = 2*j by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have bound := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)).mpr e
  unfold circuitConstant
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,← mul_div_assoc,
      mul_comm (2:ℝ) (j:ℝ),mul_comm (2:ℝ) ((j:ℝ)+1),
      mul_div_mul_left _ _ (by positivity : (j:ℝ) ≠ 0),
      mul_div_mul_left _ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  exact div_le_div_of_nonneg_right bound (by norm_num)

theorem radius_lower (j : ℕ) (hj : 2 ≤ j) :
    2 * cTwo ≤ (j:ℝ) * circuitConstant j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [circuitConstant,cTwo]
  | succ k hk ih => exact ih.trans (radius_step k (by omega))

theorem threshold (pos : 0 ≤ δ) (cut : (5 * (r:ℝ) - 4) * δ < 6*cTwo) :
    ∀ j, 2 ≤ j → j ≤ r → δ < circuitConstant j := by
  intro j hj jr
  have low := radius_lower j hj
  have x : (2:ℝ) ≤ j := by exact_mod_cast hj
  have y : (j:ℝ) ≤ r := by exact_mod_cast jr
  have t := mul_le_mul_of_nonneg_right (by linarith : 3 * (j:ℝ) ≤ 5 * r - 4) pos
  exact lt_of_mul_lt_mul_left (by linarith : (j:ℝ)*δ < (j:ℝ)*circuitConstant j) (by positivity)

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Submodule ℤ E} {v : ι → M}

private theorem extract (nz : ∀ i, (v i : E) ≠ 0)
    (distinct : ∀ i j, i ≠ j → ℝ ∙ (v i : E) ≠ ℝ ∙ (v j : E))
    (dep : ¬ LinearIndependent ℝ (fun i => (v i : E))) :
    ∃ (s : Finset ι) (d : ℕ), Circuit M (fun i : s => (v i.val : E)) d := by
  classical
  let L := univ.filter (fun s : Finset ι => ¬ LinearIndependent ℝ (fun i : s => (v i.val : E)))
  have ne : L.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun hi => dep ?_⟩⟩
    exact hi.comp (fun i => ⟨i,mem_univ i⟩) (fun _ _ h => congrArg Subtype.val h)
  obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image L Finset.card ne
  let w := fun i : s => (v i.val : E)
  let U := span ℝ (Set.range w)
  have size : finrank ℝ U < s.card := by
    have q := (mem_filter.mp hs).2
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_coe] at q
    exact lt_of_not_ge q
  have sub (t : Finset s) (ht : t.card < s.card) :
      LinearIndependent ℝ (fun i : t => w i.val) := by
    let T := t.image (Subtype.val : s → ι)
    have good : LinearIndependent ℝ (fun i : T => (v i.val : E)) := by
      by_contra bad
      have l := minimal T (mem_filter.mpr ⟨mem_univ _,bad⟩)
      rw [card_image_of_injective t Subtype.val_injective] at l
      exact ht.not_ge l
    exact good.comp (fun i : t => ⟨i.val.val,mem_image.mpr ⟨i.val,i.property,rfl⟩⟩)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : T → ι) h)))
  obtain ⟨a,ma⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) size)
  let i : s := ⟨a,ma⟩
  let t := univ.erase i
  have tc : t.card + 1 = s.card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_coe]
    omega
  have rank : finrank ℝ U + 1 = s.card := by
    have le : span ℝ (Set.range fun j : t => w j.val) ≤ U :=
      span_mono (by rintro _ ⟨j,rfl⟩; exact Set.mem_range_self j.val)
    have m := finrank_mono le
    rw [finrank_span_eq_card (sub _ (by omega)),Fintype.card_coe] at m
    omega
  refine ⟨s,finrank ℝ U,?_,by rw [Fintype.card_coe,rank],fun i => (v i.val).2,rfl,
    fun t ht => sub t (by rw [(mem_powersetCard.mp ht).2]; exact size)⟩
  have inc (j : s) : ℝ ∙ w j ≤ U :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (Set.mem_range_self j))
  have p := finrank_mono (inc i)
  rw [finrank_span_singleton (nz a)] at p
  by_contra! h
  have all (j : s) : ℝ ∙ w j = U :=
    eq_of_le_of_finrank_eq (inc j) (by rw [finrank_span_singleton (nz j.val)]; omega)
  obtain ⟨b,mb,ba⟩ := exists_mem_ne (by omega : 1 < s.card) a
  exact distinct b a ba ((all ⟨b,mb⟩).trans (all i).symm)

variable [DiscreteTopology M] [IsZLattice ℝ M] [MeasurableSpace E] [BorelSpace E]

omit [IsZLattice ℝ M] in
theorem independent (h : Normalized M)
    (cut : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j)
    (nz : ∀ i, (v i : E) ≠ 0)
    (distinct : ∀ i j, i ≠ j → ℝ ∙ (v i : E) ≠ ℝ ∙ (v j : E))
    (le : ∀ i, ‖(v i : E)‖ ≤ 2 ^ δ) :
    LinearIndependent ℝ (fun i => (v i : E)) := by
  classical
  by_contra dep
  obtain ⟨s,d,C⟩ := extract nz distinct dep
  have b := C.log_bound (a := 2 ^ δ) (fun i => le i.val)
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at b
  have q := cut d C.dim (C.rank ▸ (span ℝ (Set.range fun i : s => (v i.val : E))).finrank_le)
  have hd : (0:ℝ) < d := by exact_mod_cast lt_trans Nat.zero_lt_one C.dim
  exact (mul_neg_of_pos_of_neg hd (sub_neg.mpr q)).not_ge ((h.nonneg C.full).trans b)

theorem fourth_power (small : δ < cTwo) : ((2 : ℝ)^δ)^4 < 4/3 := by
  rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (by positivity) (by norm_num),
    Real.logb_pow,Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  unfold cTwo at small
  linarith

omit [DiscreteTopology M] [IsZLattice ℝ M] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] in
theorem unit_pair (small : δ < cTwo) {x : dual M} {y : M}
    (hx : ‖(x : E)‖ ≤ 2 ^ δ) (hy : ‖(y : E)‖ ≤ 2 ^ δ) (ne : integralPair M x y ≠ 0) :
    integralPair M x y = 1 ∨ integralPair M x y = -1 := by
  have e := (abs_real_inner_le_norm x.val y.val).trans
    (mul_le_mul hx hy (norm_nonneg _) (by positivity))
  rw [← integral_pair,← sq] at e
  have p := fourth_power small
  have q : ((2:ℝ)^δ)^2 < 2 := by nlinarith
  have i : |integralPair M x y| < 2 := by exact_mod_cast e.trans_lt q
  rw [abs_lt] at i
  omega

omit [IsZLattice ℝ M] in
private theorem area_one (h : Normalized M) {y z : M} (nz : (z : E) ≠ 0)
    (ny : (y : E) ≠ 0) (diff : ℝ ∙ (y : E) ≠ ℝ ∙ (z : E)) :
    1 ≤ ‖y.val‖^2 * ‖z.val‖^2 - ⟪y.val,z.val⟫^2 := by
  let v : Fin 2 → E := ![y.val,z.val]
  let S := span ℝ (Set.range v)
  have inside : ∀ i, v i ∈ M := by
    intro i
    fin_cases i
    · exact y.property
    · exact z.property
  have li : LinearIndependent ℝ v := by
    refine linearIndependent_fin2.mpr ⟨nz,?_⟩
    intro a e
    have le : ℝ ∙ y.val ≤ ℝ ∙ z.val :=
      (span_singleton_le_iff_mem _ _).mpr (mem_span_singleton.mpr ⟨a,e⟩)
    exact diff (eq_of_le_of_finrank_eq le
      ((finrank_span_singleton ny).trans (finrank_span_singleton nz).symm))
  have hs : Full M S := by
    apply le_antisymm sect_span_le
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨inside i,subset_span (Set.mem_range_self i)⟩
  have b : 1 ≤ vol M S := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) hs.vol_pos,
      Real.logb_one]
    exact h.nonneg hs
  have g := (one_le_pow₀ b (n := 2)).trans (gram_lattice hs li rfl inside).1
  simpa [Matrix.det_fin_two, v,real_inner_comm y.val z.val, sq] using g

private theorem close_bound {a l u p : ℝ}
    (small : a ^ 4 < 4/3) (bl : l ^ 2 ≤ a ^ 2) (bu : u ^ 2 ≤ a ^ 2)
    (vol : 1 ≤ l ^ 2 * u ^ 2 - p ^ 2) :
    a ^ 2 * (l ^ 2 + 2 * |p| + u ^ 2) < 4 := by
  have s : |p|^2 < 1/3 := by
    rw [sq_abs]
    linarith [mul_le_mul bl bu (sq_nonneg u) (sq_nonneg a)]
  have b : a ^ 2 * |p| < 2/3 := by
    have t : (a ^ 2 * |p|)^2 ≤ (2/3)^2 := by
      rw [mul_pow,← pow_mul]
      linarith [mul_le_mul small.le s.le (sq_nonneg |p|) (by norm_num : (0:ℝ) ≤ 4/3)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left bl (sq_nonneg a),mul_le_mul_of_nonneg_left bu (sq_nonneg a)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem no_two {x y z : E} (small : δ < cTwo)
    (hx : ‖x‖ ≤ 2 ^ δ) (hy : ‖y‖ ≤ 2 ^ δ) (hz : ‖z‖ ≤ 2 ^ δ)
    (py : ⟪x,y⟫ = 1 ∨ ⟪x,y⟫ = -1) (pz : ⟪x,z⟫ = 1 ∨ ⟪x,z⟫ = -1)
    (vol : 1 ≤ ‖y‖^2 * ‖z‖^2 - ⟪y,z⟫^2) : False := by
  let a := (2:ℝ)^δ
  have bound := close_bound (fourth_power small) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) vol
  have inner (v : E) (hv : ‖v‖^2 ≤ ‖y‖^2 + 2 * |⟪y,z⟫| + ‖z‖^2) : ⟪x,v⟫^2 < 4 := by
    have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
    rw [sq_abs,mul_pow] at cs
    exact (cs.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2) hv (sq_nonneg _)
      (sq_nonneg a))).trans_lt bound
  have plus := inner (y+z) (by rw [norm_add_sq_real]; linarith [le_abs_self ⟪y,z⟫])
  have minus := inner (y-z) (by rw [norm_sub_sq_real]; linarith [neg_le_abs ⟪y,z⟫])
  rw [inner_add_right] at plus
  rw [inner_sub_right] at minus
  rcases py with py|py <;> rcases pz with pz|pz <;>
    first | solve | norm_num [py,pz] at plus | norm_num [py,pz] at minus

omit [IsZLattice ℝ M] in
/-- Each dual direction can pair nontrivially with only one primal line. -/
theorem matching (h : Normalized M) (small : δ < cTwo) {x : dual M} {y z : M}
    (hx : ‖(x : E)‖ ≤ 2 ^ δ) (hy : ‖(y : E)‖ ≤ 2 ^ δ) (hz : ‖(z : E)‖ ≤ 2 ^ δ)
    (ny : integralPair M x y ≠ 0) (nz : integralPair M x z ≠ 0) :
    ℝ ∙ (y : E) = ℝ ∙ (z : E) := by
  by_contra diff
  have py : ⟪x.val,y.val⟫ = 1 ∨ ⟪x.val,y.val⟫ = -1 := by
    rw [← integral_pair]
    exact_mod_cast unit_pair small hx hy ny
  have pz : ⟪x.val,z.val⟫ = 1 ∨ ⟪x.val,z.val⟫ = -1 := by
    rw [← integral_pair]
    exact_mod_cast unit_pair small hx hz nz
  exact no_two small hx hy hz py pz
    (area_one h (by intro ez; simp [ez] at pz) (by intro ey; simp [ey] at py) diff)

/-- Each primal direction can pair nontrivially with only one dual line. -/
theorem matching_dual (h : Normalized M) (small : δ < cTwo) {x : M} {y z : dual M}
    (hx : ‖(x : E)‖ ≤ 2 ^ δ) (hy : ‖(y : E)‖ ≤ 2 ^ δ) (hz : ‖(z : E)‖ ≤ 2 ^ δ)
    (ny : integralPair M y x ≠ 0) (nz : integralPair M z x ≠ 0) :
    ℝ ∙ (y : E) = ℝ ∙ (z : E) := by
  by_contra diff
  have py : ⟪x.val,y.val⟫ = 1 ∨ ⟪x.val,y.val⟫ = -1 := by
    rw [real_inner_comm y.val x.val,← integral_pair]
    exact_mod_cast unit_pair small hy hx ny
  have pz : ⟪x.val,z.val⟫ = 1 ∨ ⟪x.val,z.val⟫ = -1 := by
    rw [real_inner_comm z.val x.val,← integral_pair]
    exact_mod_cast unit_pair small hz hx nz
  exact no_two small hx hy hz py pz
    (area_one (normalized_dual h) (by intro ez; simp [ez] at pz) (by intro ey; simp [ey] at py) diff)

end Persistence.ShortLines
