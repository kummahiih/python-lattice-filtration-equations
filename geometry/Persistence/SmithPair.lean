import Persistence.SmithBounds

/-! CCXXIX §3. Replace two integral factors by their gcd and lcm
without changing either of the two generated lattices. -/
namespace Persistence.Smith
open Submodule
variable {E : Type} [NormedAddCommGroup E]

private theorem unimodular_pair (x y : E) (a b c d : ℤ) (det : a*d - b*c = 1) :
    span ℤ ({a • x + b • y,c • x + d • y} : Set E) = span ℤ ({x,y} : Set E) := by
  let U := span ℤ ({a • x + b • y,c • x + d • y} : Set E)
  let V := span ℤ ({x,y} : Set E)
  have xV : x ∈ V := subset_span (by simp)
  have yV : y ∈ V := subset_span (by simp)
  have u : a • x + b • y ∈ U := subset_span (by simp)
  have v : c • x + d • y ∈ U := subset_span (by simp)
  refine le_antisymm (span_le.mpr (Set.pair_subset_iff.mpr ⟨?_,?_⟩))
    (span_le.mpr (Set.pair_subset_iff.mpr ⟨?_,?_⟩))
  · exact V.add_mem (V.smul_mem a xV) (V.smul_mem b yV)
  · exact V.add_mem (V.smul_mem c xV) (V.smul_mem d yV)
  · have h := U.sub_mem (U.smul_mem d u) (U.smul_mem b v)
    rwa [smul_add,smul_add,add_sub_add_comm,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
      mul_comm d a,mul_comm d b,sub_self,add_zero,← sub_smul,det,one_smul] at h
  have h := U.sub_mem (U.smul_mem a v) (U.smul_mem c u)
  rwa [smul_add,smul_add,add_sub_add_comm,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
    mul_comm c a,mul_comm c b,sub_self,zero_add,← sub_smul,det,one_smul] at h

/-- Bézout's identity gives a unimodular change before scaling and
a second unimodular change after scaling. -/
theorem pair (x y : E) (a b : ℕ) (pa : 0 < a) (pb : 0 < b) :
    ∃ u v : E, span ℤ ({u,v} : Set E) = span ℤ ({x,y} : Set E) ∧
      span ℤ ({Nat.gcd a b • u,Nat.lcm a b • v} : Set E) = span ℤ ({a • x,b • y} : Set E) := by
  let g := Nat.gcd a b
  let A := a / g
  let B := b / g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left b pa
  have ha : g*A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g*B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have la : A*b = Nat.lcm a b := by
    apply Nat.eq_of_mul_eq_mul_left pg
    rw [← mul_assoc,ha,Nat.gcd_mul_lcm]
  have lb : B*a = Nat.lcm a b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a pb)
    rw [← mul_assoc,hb,Nat.gcd_mul_lcm,mul_comm]
  obtain ⟨r,s,e⟩ := (Nat.coprime_div_gcd_div_gcd pg).isCoprime
  change r * (A:ℤ) + s * (B:ℤ) = 1 at e
  let u := (r * (A:ℤ)) • x + (s * (B:ℤ)) • y
  let v := (-1:ℤ) • x + (1:ℤ) • y
  refine ⟨u,v,unimodular_pair x y _ _ _ _ (by simpa using e),?_⟩
  have gu : g • u = r • (a • x) + s • (b • y) := by
    unfold u
    rw [smul_add,← Nat.cast_smul_eq_nsmul ℤ g,← Nat.cast_smul_eq_nsmul ℤ g,
      ← mul_smul,← mul_smul,mul_left_comm (g:ℤ) r,mul_left_comm (g:ℤ) s,
      ← Nat.cast_mul,← Nat.cast_mul,ha,hb,mul_smul,mul_smul,
      Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  have lv : Nat.lcm a b • v = -(B:ℤ) • (a • x) + (A:ℤ) • (b • y) := by
    unfold v
    rw [neg_smul,one_smul,one_smul,smul_add,smul_neg,neg_smul,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,← mul_smul,← mul_smul,lb,la]
  rw [gu,lv]
  exact unimodular_pair _ _ _ _ _ _ (by simpa using e)

end Persistence.Smith
