import Persistence.FirstLossBound
import Persistence.Maxima

/-!
CCXXIX §8.1. At zero allowance an incident block attains the full list
of short lines exactly when an integral basis is orthonormal. We prove
the assertion on the original grades and on their Euclidean duals.
-/
noncomputable section
namespace Persistence.Profile
open Module Submodule Adaptation FiniteIncidence ShortLines Cubic FirstLoss
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]

omit [IsZLattice ℝ M] in
private theorem unit_perp (h : Normalized M) {U : Submodule ℝ E}
    (hu : Full M U) (low : cost M U ≤ 0) {x : E} (mem : x ∈ M)
    (len : ‖x‖ ≤ 1) (out : x ∉ U) : ‖x‖ = 1 ∧ x ∈ Uᗮ := by
  have full := hu.adjoin mem
  have step := step_bound hu full le_sup_left (finrank_sup_span_singleton out)
    (x := x) ⟨mem,mem_sup_right (mem_span_singleton_self _)⟩ out
  have pos : 0 < ‖proj U x‖ := norm_pos_iff.mpr (mt proj_zero.mp out)
  have bound : 1 ≤ ‖proj U x‖ := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num) pos,Real.logb_one]
    exact (sub_nonneg.mpr (low.trans (h.nonneg full))).trans step
  have e := norm_sq_eq_add_norm_sq_starProjection x U
  rw [starProjection_orthogonal_val,← proj_apply] at e
  have upper := pow_le_pow_left₀ (norm_nonneg x) len 2
  have lower := one_le_pow₀ bound (n := 2)
  have vanish : U.starProjection x = 0 := norm_eq_zero.mp
    (by nlinarith [norm_nonneg (U.starProjection x)])
  refine ⟨by nlinarith [norm_nonneg x,sq_nonneg ‖U.starProjection x‖],?_⟩
  simpa only [vanish,sub_zero] using (sub_starProjection_mem_orthogonal (K := U) x)

/-- A full list of cost-zero lines supplies an actual integral orthonormal
basis. Orthogonality follows by projecting across each other line, and
equality of Gram determinant and saturated volume gives the index one. -/
theorem cubic_of_units (h : Normalized M)
    (count : (shortLines M 0).ncard = finrank ℝ E) : CubicShape M := by
  classical
  let : Fintype (shortLines M 0) := (finite_lines M 0).fintype
  let e : shortLines M 0 ≃ Fin (finrank ℝ E) :=
    Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard,count])
  obtain ⟨v,nz,line,_,le,dist⟩ := representatives M 0
  simp only [Real.rpow_zero] at le
  let w := fun i : Fin (finrank ℝ E) => (v (e.symm i) : E)
  have orth : Orthonormal ℝ w := by
    constructor
    · intro i
      exact (unit_perp h full_bot cost_bot.le (v (e.symm i)).property
        (le _) (nz _)).1
    intro i j ne
    let l := e.symm i
    let r := e.symm j
    have out : (v r : E) ∉ l.val := by
      intro hx
      have sub : ℝ ∙ (v r : E) ≤ l.val := (span_singleton_le_iff_mem _ _).mpr hx
      have eq := eq_of_le_of_finrank_eq sub ((finrank_span_singleton (nz r)).trans
        l.property.2.1.symm)
      exact dist r l (fun e' => ne.symm (e.symm.injective e')) (eq.trans (line l).symm)
    have perp := (unit_perp h l.property.1 l.property.2.2 (v r).property (le _) out).2
    exact (mem_orthogonal _ _).mp perp _ (by
      change (v l : E) ∈ l.val
      rw [← line l]
      exact mem_span_singleton_self _)
  have sp : span ℝ (Set.range w) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card orth.linearIndependent,Fintype.card_fin]
  have volume : vol M ⊤ = 1 := by
    apply (Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 2)).injOn
      (Set.mem_Ioi.mpr (full_top (M := M)).vol_pos) (Set.mem_Ioi.mpr (by norm_num))
    rw [Real.logb_one]
    exact h.unit
  have eq : vol M ⊤ ^ 2 = (Matrix.gram ℝ w).det := by
    rw [volume,Matrix.gram_eq_one_iff_orthonormal.mpr orth,Matrix.det_one,one_pow]
  obtain ⟨b,hb⟩ := (gram_lattice (M := M) full_top orth.linearIndependent sp
    (fun i => (v (e.symm i)).property)).2.mp eq
  have sat : sect M ⊤ = M := inf_eq_left.mpr (fun _ _ => trivial)
  refine ⟨_,b.map (LinearEquiv.ofEq _ _ sat),?_⟩
  have same (i) : ((b.map (LinearEquiv.ofEq _ _ sat)) i : E) = w i := by
    rw [Basis.map_apply]
    exact hb i
  rwa [funext same]

theorem cubic_units (cube : CubicShape M) :
    (shortLines M 0).ncard = finrank ℝ E ∧ dual M = M := by
  obtain ⟨m,b,ho⟩ := cube
  have eq : m = finrank ℝ E := by
    rw [← ZLattice.rank ℝ M,finrank_eq_card_basis b,Fintype.card_fin]
  subst m
  have hl := full_lists ho (le_refl (0:ℝ)) (by intros; norm_num)
  exact ⟨hl.2.2.2.1,Cubic.dual_eq ho⟩

/-- At each vulnerable zero-allowance boundary the two incident grades
must be cubic. Grades that have no such boundary are unrestricted. -/
theorem zero_cube {d : ℕ} (z : Profile M d) (h : z.Exact) (p : ℕ) [Fact p.Prime]
    (zero : ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
      Real.logb 2 p - z.gap i = 0) :
    Maxima z.normalized p z.gap (vulnerable p z.gap) ↔
      ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
        CubicShape (z.normalized i) ∧ CubicShape (z.normalized j) := by
  constructor
  · intro mx i j adj vuln
    specialize mx i j vuln adj
    dsimp only at mx
    rw [zero i j adj vuln] at mx
    have left := cubic_of_units (normalized_dual (z.semistable h i)) mx.1
    have eq := (cubic_units left).2
    rw [dual_dual] at eq
    rw [← eq] at left
    exact ⟨left,cubic_of_units (z.semistable h j) mx.2.1⟩
  intro cubes i j vuln adj
  dsimp only
  rw [zero i j adj vuln]
  obtain ⟨ci,cj⟩ := cubes i j adj vuln
  obtain ⟨lc,dual⟩ := cubic_units ci
  obtain ⟨rc,_⟩ := cubic_units cj
  rw [dual]
  obtain ⟨U,hu,a⟩ := longest_line (z.width_pos i) lc
  obtain ⟨V,hv,b⟩ := longest_line (z.width_pos j) rc
  exact ⟨lc,rc,U,hu,V,hv,a,b,add_nonpos hu.2.2 hv.2.2⟩

end Persistence.Profile
