import LatticeFiltration.SupportPrice

/-!
The distinguishability gap and the small-radius control.

The masks in SupportPrice.Tests hard-code q = 5, with vacancies allowed:
U may be nonzero only at 3 modulo 6, V only at 5 or 25 modulo 30.
Tests contains periodicity, the U normalization, zero mixed comparisons
and matching diagonal comparisons. The latter give the V normalization.
The circle and endpoint hypotheses are supplied by the scalar model.
-/
namespace SupportScope

open Lean.Grind SupportFourier SupportQuadrature SupportPrice
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F] {r : Ray F} {bar : Conjugation r}

/-- Theorem 7 in the range where distinguishability changes the minimum. -/
theorem compulsory_phase_overlap {A B L : Nat}
    (radius : 7 ≤ A ∧ A ≤ 9) (sizes : 1 ≤ B ∧ 0 < L)
    (γ : Circle bar (L : Int)) (e : Endpoint γ B)
    (U V : Int → F) (tests : Tests γ A B U V) (short : L < 4*B+2) :
    ∃ d : Int, -2*B ≤ d ∧ d ≤ 2*B ∧ d ≠ 0 ∧
      cross (30*L) (γ.χ 1) bar.map U U 0 d = cross (30*L) (γ.χ 1) bar.map V V 0 d ∧
      cross (30*L) (γ.χ 1) bar.map V V 0 d ≠ 0 :=
  raw_compulsory_overlap γ e A radius.1 sizes.2 (by omega) U V tests

/-- Only the nonconstant phase moments of V need to vanish. -/
theorem orthogonal_lower_bound {A B L : Nat}
    (radius : 7 ≤ A ∧ A ≤ 9) (sizes : 1 ≤ B ∧ 0 < L)
    (γ : Circle bar (L : Int)) (e : Endpoint γ B)
    (U V : Int → F) (tests : Tests γ A B U V)
    (zero : ∀ d : Int, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*L) (γ.χ 1) bar.map V V 0 d = 0) :
    4*B+2 ≤ L := by
  have lower := raw_orthogonal_bound γ e A radius.1 sizes.2 U V tests zero
  omega

/-- The uniform word on residue 21 (false) or 5 (true), scaled by c. -/
def uniform (c : F) (j : Bool) (x : Int) : F := sparse j x * c

/-- With c = 1/√3 in the complex model, all original error images are
orthonormal at A = B = 1 and L = 3. Thus dropping the radius hypothesis
from the two conclusions above would fail even for normalized words. -/
theorem three_period_example (γ : Circle bar ((3 : Nat) : Int))
    (c : F) (scale : ((3 : Nat) : F) * (c * bar.map c) = 1) :
    Tests γ 1 1 (uniform c false) (uniform c true) ∧
    ∀ (j k : Bool) (h d : Int), -2 ≤ h → h ≤ 2 → -2 ≤ d → d ≤ 2 →
      cross 90 (γ.χ 1) bar.map (uniform c j) (uniform c k) h d =
        if j = k ∧ h = 0 ∧ d = 0 then 1 else 0 := by
  have signs : fixesSigns bar.map := by
    refine ⟨bar.zero, bar.one, ?_⟩
    have eq := bar.sub 0 1
    rw [bar.zero, bar.one] at eq
    rw [show (0 : F) - 1 = -1 by grind] at eq
    exact eq
  have root : γ.χ 1 ^ (90 : Nat) = 1 := by
    rw [frequency, ← γ.zero]
    exact (γ.primitive _ _).mpr (by decide)
  have gram (j k : Bool) (h d : Int) (lo : -2 ≤ h) (hi : h ≤ 2)
      (dl : -2 ≤ d) (dh : d ≤ 2) :
      cross 90 (γ.χ 1) bar.map (uniform c j) (uniform c k) h d =
        if j = k ∧ h = 0 ∧ d = 0 then 1 else 0 := by
    have scaled :
        cross 90 (γ.χ 1) bar.map (uniform c j) (uniform c k) h d =
        cross 90 (γ.χ 1) bar.map (sparse j) (sparse k) h d * (c * bar.map c) := by
      unfold cross uniform
      rw [← total_scale]
      apply total_congr
      intro i _
      rw [bar.mul]
      grind
    have eq := sparse_orthogonal 1 (γ.χ 1) bar.map j k h d signs
      (primitive_root γ) root (by omega) (by omega)
    rw [scaled]
    change cross (30*(2*1+1)) (γ.χ 1) bar.map (sparse j) (sparse k) h d * _ = _
    rw [eq]
    split
    · exact scale
    · exact Semiring.zero_mul _
  have per (j : Bool) : Periodic 3 (uniform c j) := by
    intro x k
    unfold uniform sparse
    rw [show (x+k*((30*3 : Nat) : Int))%30 = x%30 by omega]
  refine ⟨⟨per false, per true, ?_, ?_, ?_, ?_, ?_⟩, gram⟩
  · intro x hx
    unfold uniform sparse at hx
    split at hx
    · simp [sparseResidue] at *
      omega
    · exact (hx (Semiring.zero_mul _)).elim
  · intro x hx
    unfold uniform sparse at hx
    split at hx
    · left
      simp [sparseResidue] at *
      omega
    · exact (hx (Semiring.zero_mul _)).elim
  · exact gram false false 0 0 (by decide) (by decide) (by decide) (by decide)
  · intro h d lo hi dl dh
    simpa using gram false true h d (by omega) (by omega) (by omega) (by omega)
  · intro h d lo hi dl dh
    have u := gram false false h d (by omega) (by omega) (by omega) (by omega)
    have v := gram true true h d (by omega) (by omega) (by omega) (by omega)
    simp only [true_and] at u v
    exact u.trans v.symm

end SupportScope
