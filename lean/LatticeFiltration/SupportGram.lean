import LatticeFiltration.SupportFourier
import LatticeFiltration.SupportInterpolation
import LatticeFiltration.SupportQuadrature
import LatticeFiltration.SupportObstruction

/-!
The blocks of the Gram matrix refer to the original Weyl operators.
For a fixed shift, translating the phase indices from [-B,B] to [0,2B]
does not change inner products. Gram action is therefore evaluation of
a polynomial against each conjugate monomial with positive weights.
-/
namespace SupportGram
open Lean.Grind SupportQuadrature SupportInterpolation SupportFourier

variable {F : Type} [Field F]

/-- Every off-shift block of the common Gram matrix vanishes, without a
short-length assumption. -/
theorem off_shift (N : Nat) (ω : F) (star : F → F) (U V : Int → F)
    (sz : star 0 = 0)
    (u : ∀ x, U x ≠ 0 → x%6 = 3)
    (v : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (h d : Int) (lo : -28 ≤ h) (hi : h ≤ 28) (nz : h ≠ 0)
    (eq : cross N ω star U U h d = cross N ω star V V h d) :
    cross N ω star U U h d = 0 ∧ cross N ω star V V h d = 0 := by
  by_cases e : ∃ x : Int, U x ≠ 0 ∧ U (x+h) ≠ 0
  · obtain ⟨x, a, b⟩ := e
    rw [eq]
    suffices cross N ω star V V h d = 0 from ⟨this, this⟩
    apply total_zero
    intro i _
    by_cases vi : V i = 0
    · rw [vi, Semiring.zero_mul, Semiring.zero_mul]
    have vy : V (i+h) = 0 := by
      exact Classical.byContradiction fun hy =>
        nz (SupportObstruction.common_lag x i h lo hi (u _ a) (u _ b) (v _ vi) (v _ hy))
    rw [vy, sz, Semiring.mul_zero, Semiring.zero_mul]
  · rw [← eq]
    suffices cross N ω star U U h d = 0 from ⟨this, this⟩
    apply total_zero
    intro i _
    by_cases ui : U i = 0
    · rw [ui, Semiring.zero_mul, Semiring.zero_mul]
    have uy : U (i+h) = 0 := Classical.byContradiction fun hy => e ⟨i,ui,hy⟩
    rw [uy, sz, Semiring.mul_zero, Semiring.zero_mul]

variable {r : Ray F} (bar : Conjugation r)

theorem linear_test (xs : List F) (p f : F → F) (cs : List F)
    (rows : ∀ k : Nat, k < cs.length →
       mean p (fun z => f z * bar.map (z^k)) xs = 0) :
    mean p (fun z => f z * bar.map (evaluate z cs)) xs = 0 := by
  induction cs with
  | nil => exact zero_on_support _ _ _ (by intro i _; rw [evaluate, bar.zero, Semiring.mul_zero])
  | cons a cs ih =>
    have e := mean_congr p (fun z => f z * bar.map (evaluate z (a::cs)))
      (fun z => f z * bar.map (evaluate z cs) + bar.map a * (f z * bar.map (z^cs.length))) xs
      (by intro z _; rw [evaluate, bar.add, bar.mul]; grind)
    rw [e, mean_add, mean_scale, rows cs.length (by simp), Semiring.mul_zero,
      ih (fun k hk => rows k (by simp; omega))]
    grind

theorem conjugate_zero (x : F) (e : bar.map x = 0) : x = 0 := by
  apply Classical.byContradiction
  intro ne
  have inv : x * x⁻¹ = 1 := Field.mul_inv_cancel ne
  have t := congrArg bar.map inv
  rw [bar.mul, bar.one, e, Semiring.zero_mul] at t
  exact Field.zero_ne_one t

/-- Trivial kernel for each phase Gram block. Descending coefficient order
is used, so each row is the weighted inner product of a monomial and the
linear combination of the columns. -/
theorem phase_kernel [DecidableEq F] (xs cs : List F) (p : F → F)
    (distinct : xs.Nodup) (len : cs.length ≤ xs.length)
    (pos : ∀ z ∈ xs, r.mem (p z) ∧ p z ≠ 0)
    (rows : ∀ k : Nat, k < cs.length →
      mean p (fun z => evaluate z cs * bar.map (z^k)) xs = 0) :
    ∀ a ∈ cs, a = 0 := by
  let f : F → F := fun z => evaluate z cs * bar.map (evaluate z cs)
  have zero : mean p f xs = 0 := linear_test bar xs p (fun z => evaluate z cs) cs rows
  have neg : mean p (fun z => -f z) xs = 0 := by
    have e := mean_congr p (fun z => -f z) (fun z => (-1)*f z) xs (by intro z _; grind)
    rw [e, mean_scale, zero, Semiring.mul_zero]
  have point := pointwise_zero r xs p (fun z => -f z) (by
    intro z hz
    rw [show -(p z * -f z) = p z * f z by grind]
    exact r.mul (pos z hz).1 (bar.norm _)) (fun z hz => (pos z hz).2) neg
  apply vandermonde xs cs distinct len
  intro z hz
  have h : f z = 0 := by have eq := point z hz; grind
  exact (Field.of_mul_eq_zero h).elim id (fun e => conjugate_zero bar _ e)

end SupportGram
