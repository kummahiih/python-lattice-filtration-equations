import Persistence.Threshold
import Persistence.TraceRigidity

/-!
CCXXX §4.1. Realize the Gram deformation on an actual Euclidean
lattice. Primitive differences generate the sum-zero hyperplane.
-/
noncomputable section
namespace Persistence.Deformation
open Submodule Module Finset
open scoped RealInnerProductSpace
variable {k : ℕ} {t : ℝ}

abbrev Ambient (k : ℕ) := EuclideanSpace ℝ (Fin k)
def axis (i : Fin k) : Ambient k := EuclideanSpace.single i 1
def ones (k : ℕ) : Ambient k := ∑ i : Fin k, axis i

def v (t : ℝ) (i : Fin k) : Ambient k :=
  Real.sqrt (scale k t) • (axis i + (t / (1 + Real.sqrt (1 + k*t))) • ones k)

def lattice (k : ℕ) (t : ℝ) := span ℤ (Set.range (@v k t))

theorem axis_dot (i j : Fin k) : ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem dot (ht : 0 ≤ t) (i j : Fin k) :
    ⟪v t i, v t j⟫ = scale k t * ((if i = j then 1 else 0) + t) := by
  have ao (i : Fin k) : ⟪axis i,ones k⟫ = 1 := by simp [ones,inner_sum,axis_dot]
  have oa (i : Fin k) : ⟪ones k,axis i⟫ = 1 := (real_inner_comm _ _).trans (ao i)
  have oo : ⟪ones k,ones k⟫ = (k:ℝ) := by
    conv_lhs => lhs; unfold ones
    simp [sum_inner,ao]
  let r := Real.sqrt (1 + (k:ℝ)*t)
  have pr : 0 < 1 + r := by unfold r; positivity
  have sqr : r^2 = 1 + (k:ℝ)*t := Real.sq_sqrt (by positivity)
  have e : t/(1+r) + t/(1+r) + t/(1+r)*(t/(1+r)*k) = t := by
    field_simp
    nlinarith only [congrArg (fun z => t*z) sqr]
  rw [v,v,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    Real.sq_sqrt (scale_pos ht).le,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    axis_dot,ao,oa,oo]
  congr 1
  unfold r at e
  linarith only [e]

theorem gram_eq (ht : 0 ≤ t) :
    Matrix.gram ℝ (@v k t) = scale k t • model (Fin k) t := by
  ext i j
  simp [model,onesMatrix,Matrix.gram_apply,dot ht, Matrix.one_apply]

theorem det_one (hk : 1 < k) (ht : 0 ≤ t) : (Matrix.gram ℝ (@v k t)).det = 1 := by
  rw [gram_eq ht,Matrix.det_smul,model_det,Fintype.card_fin,scale_det hk ht]

theorem gram_pos (hk : 1 < k) (ht : 0 ≤ t) :
    (scale k t • model (Fin k) t).PosDef := by
  rw [← gram_eq ht,(Matrix.posSemidef_gram ℝ _).posDef_iff_det_ne_zero,det_one hk ht]
  exact one_ne_zero

theorem independent (hk : 1 < k) (ht : 0 ≤ t) : LinearIndependent ℝ (@v k t) :=
  Matrix.linearIndependent_of_det_gram_ne_zero (by rw [det_one hk ht]; exact one_ne_zero)

theorem spans (hk : 1 < k) (ht : 0 ≤ t) : span ℝ (Set.range (@v k t)) = ⊤ := by
  apply eq_top_of_finrank_eq
  rw [finrank_span_eq_card (independent hk ht),finrank_euclideanSpace]

def basis (hk : 1 < k) (ht : 0 ≤ t) : Basis (Fin k) ℤ (lattice k t) :=
  Basis.span ((independent hk ht).restrict_scalars' ℤ)

theorem basis_apply (hk : 1 < k) (ht : 0 ≤ t) (i : Fin k) :
    (basis hk ht i : Ambient k) = v t i := by
  exact congrArg Subtype.val (Basis.span_apply ((independent hk ht).restrict_scalars' ℤ) i)

instance [hk : Fact (1 < k)] [ht : Fact (0 ≤ t)] : DiscreteTopology (lattice k t) := by
  let b := Basis.mk (independent hk.out ht.out) (spans hk.out ht.out).ge
  have eq : span ℤ (Set.range b) = lattice k t := by rw [Basis.coe_mk]; rfl
  rw [← eq]
  infer_instance

instance [hk : Fact (1 < k)] [ht : Fact (0 ≤ t)] : IsZLattice ℝ (lattice k t) where
  span_top := by rw [lattice,span_span_of_tower,spans hk.out ht.out]

theorem volume_one (hk : 1 < k) (ht : 0 ≤ t) : vol (lattice k t) ⊤ = 1 := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ t) := ⟨ht⟩
  have eq : lattice k t = sect (lattice k t) ⊤ := Eq.symm (inf_eq_left.mpr (fun _ _ => trivial))
  let b := (basis hk ht).map (LinearEquiv.ofEq _ _ eq)
  have be : (fun i => (b i : Ambient k)) = @v k t := by
    funext i
    rw [Basis.map_apply]
    exact basis_apply hk ht i
  have e := gram_vol full_top b
  rw [be,det_one hk ht] at e
  nlinarith [(full_top (M := lattice k t)).vol_pos]

theorem line_length (ht : 0 ≤ t) (i : Fin k) :
    ‖v t i‖ ^ 2 = scale k t * (1 + t) := by
  rw [← real_inner_self_eq_norm_sq,dot ht,ite_eq_left rfl]

theorem line_log (hk : 1 < k) (i : Fin k) :
    Real.logb 2 ‖v (wall k) i‖ = threshold k :=
  (sq_eq_wall hk (norm_pos_iff.mpr ((independent hk (wall_pos hk).le).ne_zero i))).mp
    (line_length (wall_pos hk).le i)

/-- A vector is in this hyperplane precisely when the coefficients
in the displayed basis sum to zero. -/
def plane (k : ℕ) (t : ℝ) : Submodule ℝ (Ambient k) :=
  (ℝ ∙ ∑ i : Fin k, v t i)ᗮ

theorem normal_dot (ht : 0 ≤ t) (i : Fin k) :
    ⟪∑ j : Fin k, v t j, v t i⟫ = scale k t * (1 + k*t) := by
  simp [sum_inner,dot ht, ← mul_sum,sum_add_distrib]

theorem outside_plane (ht : 0 ≤ t) (i : Fin k) : v t i ∉ plane k t := by
  have hp := scale_pos (k := k) ht
  rw [plane,mem_orthogonal_singleton_iff_inner_right,normal_dot ht]
  positivity

theorem plane_iff (ht : 0 ≤ t) (a : Fin k → ℝ) :
    ∑ i, a i • v t i ∈ plane k t ↔ ∑ i, a i = 0 := by
  have hp := scale_pos (k := k) ht
  rw [plane,mem_orthogonal_singleton_iff_inner_right,inner_sum]
  simp only [real_inner_smul_right,normal_dot ht,← sum_mul]
  exact mul_eq_zero.trans (or_iff_left (by positivity))

abbrev Off (j : Fin k) := ↥(univ.erase j)
def diff (t : ℝ) (j : Fin k) (i : Off j) := v t i.val - v t j

theorem diff_det (hk : 1 < k) (ht : 0 ≤ t) (j : Fin k) :
    (Matrix.gram ℝ (diff t j)).det = scale k t ^ (k-1) * k := by
  have mat : Matrix.gram ℝ (diff t j) = scale k t • model (Off j) 1 := by
    ext x y
    have hx : x.val ≠ j := (mem_erase.mp x.property).1
    have hy : j ≠ y.val := (mem_erase.mp y.property).1.symm
    rw [Matrix.gram_apply,diff,diff,inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [dot ht,ite_eq_right hx,ite_eq_right hy,ite_true,Subtype.val_inj,
      Matrix.smul_apply,smul_eq_mul,model,Matrix.add_apply,Matrix.one_apply,
      onesMatrix,Matrix.of_apply]
    ring
  have card : Fintype.card (Off j) = k - 1 := by simp [Off]
  rw [mat, Matrix.det_smul,model_det,card,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
  ring

theorem diff_mem (ht : 0 ≤ t) (j : Fin k) (i : Off j) :
    diff t j i ∈ sect (lattice k t) (plane k t) := by
  constructor
  · exact (lattice k t).sub_mem (subset_span (Set.mem_range_self _))
      (subset_span (Set.mem_range_self _))
  change diff t j i ∈ plane k t
  rw [plane,mem_orthogonal_singleton_iff_inner_right,diff,inner_sub_right,
    normal_dot ht,normal_dot ht,sub_self]

theorem sect_plane (ht : 0 ≤ t) (j : Fin k) :
    span ℤ (Set.range (diff t j)) = sect (lattice k t) (plane k t) := by
  let D := span ℤ (Set.range (diff t j))
  have sub : D ≤ sect (lattice k t) (plane k t) :=
    span_le.mpr (Set.range_subset_iff.mpr (diff_mem ht j))
  have quotient (y : Ambient k) (hy : y ∈ lattice k t) :
      ∃ n : ℤ, y - n • v t j ∈ D := by
    change y ∈ span ℤ (Set.range (@v k t)) at hy
    induction hy using span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      refine ⟨1,?_⟩
      rw [one_smul]
      by_cases h : i = j
      · rw [h,sub_self]; exact D.zero_mem
      exact subset_span ⟨⟨i,mem_erase.mpr ⟨h,mem_univ i⟩⟩,rfl⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨m,hm⟩ := ha
      obtain ⟨n,hn⟩ := hb
      exact ⟨m+n,by rw [add_smul,add_sub_add_comm]; exact D.add_mem hm hn⟩
    | smul a b _ hb =>
      obtain ⟨n,hn⟩ := hb
      exact ⟨a*n,by rw [mul_smul,← smul_sub]; exact D.smul_mem a hn⟩
  refine le_antisymm sub ?_
  intro y hy
  obtain ⟨n,hn⟩ := quotient y hy.1
  have mem : n • v t j ∈ plane k t := by
    simpa using (plane k t).sub_mem hy.2 (sub hn).2
  rw [← Int.cast_smul_eq_zsmul ℝ,plane,mem_orthogonal_singleton_iff_inner_right,
    real_inner_smul_right,normal_dot ht] at mem
  have hp := scale_pos (k := k) ht
  have z : n = 0 := by exact_mod_cast (mul_eq_zero.mp mem).resolve_right (by positivity)
  simpa only [z,zero_smul,sub_zero] using hn

theorem diff_independent (hk : 1 < k) (ht : 0 ≤ t) (j : Fin k) :
    LinearIndependent ℝ (diff t j) := by
  have hp := scale_pos (k := k) ht
  have pk : 0 < k := by omega
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [diff_det hk ht j]
  positivity

theorem plane_rank (hk : 1 < k) (ht : 0 ≤ t) :
    finrank ℝ (plane k t) = k - 1 := by
  let j : Fin k := ⟨0,by omega⟩
  have h : span ℝ (Set.range (diff t j)) ≤ plane k t :=
    span_le.mpr (Set.range_subset_iff.mpr (fun i => (diff_mem ht j i).2))
  have lower := Submodule.finrank_mono h
  rw [finrank_span_eq_card (diff_independent hk ht j),show Fintype.card (Off j) = k-1 by
    simp [Off]] at lower
  have upper := Submodule.finrank_lt_finrank_of_lt (show plane k t < ⊤ from
    lt_top_iff_ne_top.mpr (fun h => outside_plane ht j (h.symm ▸ (show v t j ∈
      (⊤ : Submodule ℝ (Ambient k)) from trivial))))
  rw [finrank_top,finrank_euclideanSpace_fin] at upper
  omega

theorem plane_full (hk : 1 < k) (ht : 0 ≤ t) : Full (lattice k t) (plane k t) := by
  let j : Fin k := ⟨0,by omega⟩
  unfold Full
  rw [← sect_plane ht j, span_span_of_tower]
  apply eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr
    (fun i => (diff_mem ht j i).2)))
  rw [plane_rank hk ht, finrank_span_eq_card (diff_independent hk ht j)]
  simp [Off]

theorem plane_volume (hk : 1 < k) (ht : 0 ≤ t) :
    vol (lattice k t) (plane k t) ^ 2 = scale k t ^ (k-1) * k := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ t) := ⟨ht⟩
  let j : Fin k := ⟨0,by omega⟩
  let b := (Basis.span ((diff_independent hk ht j).restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ (sect_plane ht j))
  have be : (fun i => (b i : Ambient k)) = diff t j := by
    funext i
    rw [Basis.map_apply,Basis.span_apply]
    rfl
  rw [gram_vol (plane_full hk ht) b,be,diff_det hk ht j]

theorem plane_cost (hk : 1 < k) :
    cost (lattice k (wall k)) (plane k (wall k)) = ((k:ℝ)-1) * threshold k := by
  have e := log_plane hk
  rw [← plane_volume hk (wall_pos hk).le,Real.logb_pow,Nat.cast_ofNat] at e
  unfold cost
  linarith

theorem line_cost (hk : 1 < k) (ht : 0 ≤ t) (i : Fin k) :
    Full (lattice k t) (ℝ ∙ v t i) ∧ cost (lattice k t) (ℝ ∙ v t i) = lineSlope k t := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ t) := ⟨ht⟩
  have mem : v t i ∈ lattice k t := subset_span (Set.mem_range_self _)
  have f := (full_bot (M := lattice k t)).adjoin mem
  rw [bot_sup_eq] at f
  refine ⟨f,?_⟩
  have bottom (z : Ambient k) : proj ⊥ z = z := by rw [proj_apply]; simp
  have g : Generates (lattice k t) ⊥ (ℝ ∙ v t i) (v t i) := by
    refine ⟨⟨mem,mem_span_singleton_self _⟩,(independent hk ht).ne_zero i,?_⟩
    intro y hy
    rw [bottom,bottom]
    have e := Adaptation.inside_coordinate (lattice k t) (basis hk ht) {i}
    rw [Set.image_singleton, Set.image_singleton, Basis.ofZLatticeBasis_apply,
      basis_apply] at e
    let x : lattice k t := ⟨y,hy.1⟩
    have h : x ∈ ℤ ∙ basis hk ht i := e ▸ (show x ∈ Adaptation.inside (lattice k t)
      (ℝ ∙ v t i) from hy.2)
    obtain ⟨n,hn⟩ := mem_span_singleton.mp h
    exact ⟨n,by rw [← basis_apply hk ht i]; exact congrArg Subtype.val hn.symm⟩
  have c := g.increment full_bot f bot_le
  rw [cost_bot,sub_zero,bottom] at c
  rw [c,lineSlope,← line_length ht i,Real.logb_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _
    (by norm_num)]

end Persistence.Deformation
