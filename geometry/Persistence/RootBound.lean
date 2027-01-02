import Persistence.DeformationSections

/-!
CCXXIX §8.1. A uniform margin for positive proper sections of a
normalized root lattice. The supporting line to the logarithm at the
section rank gives a lower bound independent of the ambient rank
after clearing the normalization exponent.
-/
noncomputable section
namespace Persistence.Deformation
open Submodule Module
open scoped RealInnerProductSpace
variable {k n : ℕ}

private theorem root_margin {r : ℕ} (hr : 0 < r) (lt : r < k) :
    1/12 ≤ (k:ℝ) * Real.logb 2 (1+r) - r * Real.logb 2 (1+k) := by
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have step : (r:ℝ)+1 ≤ k := by exact_mod_cast lt
  have log_two : (7:ℝ)/12 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
    have g := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h g
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at g
    linarith
  have left : 1/12 ≤ Real.log (1+(r:ℝ)) - r/(1+r) := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (2:ℝ)/(1+(r:ℝ)) by positivity)
    rw [Real.log_div (by norm_num) (by positivity)] at h
    have g : (2:ℝ)/(1+r) + r/(1+r) ≤ 3/2 := by
      rw [← add_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have right : Real.log (1+(k:ℝ)) - Real.log (1+(r:ℝ)) ≤ ((k:ℝ)-r)/(1+r) := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (1+(k:ℝ))/(1+(r:ℝ)) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    apply h.trans_eq
    field_simp
    ring
  have pos : 0 < Real.log 2 := by linarith
  rw [Real.logb,Real.logb,← mul_div_assoc,← mul_div_assoc,← sub_div,le_div_iff₀ pos]
  have low := mul_le_mul_of_nonneg_left left (show 0 ≤ (k:ℝ)-r by linarith)
  have high := mul_le_mul_of_nonneg_left right (Nat.cast_nonneg r)
  rw [← mul_div_assoc] at high
  rw [mul_sub,← mul_div_assoc _ (r:ℝ),mul_comm ((k:ℝ)-r) (r:ℝ)] at low
  linarith only [low,high,step,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M]
    {w : Fin k → E} {U : Submodule ℝ E}

/-- Every positive proper rational section of the normalized root
lattice costs more than the full allowance for a block of width ≤ n. -/
theorem root_bound (hk : 0 < k) (kn : k ≤ n) (rk : finrank ℝ E = k)
    (sp : span ℤ (Set.range w) = M)
    (dot : ∀ i j, ⟪w i,w j⟫ = scale k 1 * ((if i = j then 1 else 0)+1))
    (hu : Full M U) (pos : ⊥ < U) (proper : U < ⊤) :
    (n:ℝ) * (1 / (100*(n:ℝ)^3)) < cost M U := by
  have hi := finrank_lt_finrank_of_lt proper
  rw [finrank_top,rk] at hi
  have lo := finrank_lt_finrank_of_lt pos
  rw [finrank_bot] at lo
  have margin := root_margin lo hi
  have hs := scale_pos (k := k) (by norm_num : (0:ℝ) ≤ 1)
  have lower := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (pow_pos hu.vol_pos 2)).mpr (section_bound sp dot zero_le_one le_rfl hu)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, log_scale zero_le_one,
    mul_one,mul_one,Real.logb_pow,Nat.cast_ofNat] at lower
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have nk : (k:ℝ) ≤ n := by exact_mod_cast kn
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  apply lt_of_mul_lt_mul_left _ kp.le
  calc
    _ < (1:ℝ)/24 := by
      field_simp
      nlinarith
    _ ≤ _ := by
      have v := mul_le_mul_of_nonneg_left lower kp.le
      rw [mul_add,mul_left_comm,mul_div_cancel₀ _ kp.ne'] at v
      unfold cost
      linarith only [margin,v]

end Persistence.Deformation
