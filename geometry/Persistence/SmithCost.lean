import Persistence.HyperplaneBound
import Persistence.Scaling

/-! CCXXIX §3. Actual placements of a Smith diagonal in an integral
basis. A common sublattice at each pivot gives the nested cost bounds
without choosing a prime factorization. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset Matrix
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V : Submodule ℝ E}
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → ℝ}

theorem between_of_le [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] (le : N ≤ M) :
    ∃ m, Between M N m := by
  let G := N.toAddSubgroup.addSubgroupOf M.toAddSubgroup
  have pos : 0 < (G.index : ℝ) := by
    change 0 < (N.toAddSubgroup.relIndex M.toAddSubgroup : ℝ)
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
    exact div_pos (ZLattice.covolume_pos _ _) (ZLattice.covolume_pos _ _)
  exact ⟨G.index,by exact_mod_cast pos,fun x hx => G.nsmul_index_mem ⟨x,hx⟩,le⟩

/-- An inclusion bounds the cost increase of a subquotient by that of
the whole space. The unused two increments are nonnegative. -/
theorem nested [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology N] [IsZLattice ℝ N]
    (le : N ≤ M) (hu : Full M U) (hv : Full M V) (uv : U ≤ V) :
    0 ≤ (cost N V - cost N U) - (cost M V - cost M U) ∧
    (cost N V - cost N U) - (cost M V - cost M U) ≤ cost N ⊤ - cost M ⊤ := by
  obtain ⟨m,h⟩ := between_of_le le
  refine ⟨sub_nonneg.mpr (h.bounds hu hv uv).1,?_⟩
  have left := (h.bounds full_bot hu bot_le).1
  rw [cost_bot,cost_bot] at left
  linarith only [left,(h.bounds hv full_top le_top).1]

def lattice (b : Basis ι ℝ E) (t : ι → ℝ) := span ℤ (Set.range fun i => t i • b i)

def Over (M N : Submodule ℤ E) (t : ι → ℝ) :=
  ∃ b : Basis ι ℝ E, span ℤ (Set.range b) = M ∧ lattice b t = N

variable (b : Basis ι ℝ E)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lattice_le {s : ι → ℝ} (dvd : ∀ i, ∃ m : ℕ, t i = (m:ℝ) * s i) :
    lattice b t ≤ lattice b s := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨m,hm⟩ := dvd i
  change t i • b i ∈ lattice b s
  rw [hm,mul_smul,Nat.cast_smul_eq_nsmul]
  exact (lattice b s).toAddSubgroup.nsmul_mem (subset_span (Set.mem_range_self i)) m

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem constant (a : ℝ) : lattice b (fun _ => a) = dilate a (span ℤ (Set.range b)) := by
  rw [dilate,Submodule.map_span,← Set.range_comp]
  rfl

omit [FiniteDimensional ℝ E] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
theorem full_lattice (ht : ∀ i, 0 < t i) :
    ∃ (_ : DiscreteTopology (lattice b t)), IsZLattice ℝ (lattice b t) := by
  let c := b.unitsSMul (fun i => Units.mk0 (t i) (ht i).ne')
  have eq : lattice b t = span ℤ (Set.range c) := by
    rw [lattice,show (fun i => t i • b i) = c from funext (fun i =>
      (Basis.unitsSMul_apply (v:=b) (w:=fun i => Units.mk0 (t i) (ht i).ne') i).symm)]
  rw [eq]
  exact ⟨inferInstance,inferInstance⟩

theorem volume :
    vol (span ℤ (Set.range b)) ⊤ ^ 2 = (gram ℝ b).det := by
  let S := span ℤ (Set.range b)
  have f : Full S ⊤ := full_top
  let s : sect S ⊤ = S := by ext; simp [sect]
  let c := (b.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ s.symm)
  rw [gram_vol f c]
  have e : (fun i => (c i : E)) = b := by
    funext i
    rw [Basis.map_apply]
    exact b.restrictScalars_apply ℤ i
  rw [e]

theorem total (ht : ∀ i, 0 < t i) :
    cost (lattice b t) ⊤ = cost (span ℤ (Set.range b)) ⊤ + ∑ i, Real.logb 2 (t i) := by
  let c := b.unitsSMul (fun i => Units.mk0 (t i) (ht i).ne')
  have eq (i : ι) : c i = t i • b i := Basis.unitsSMul_apply i
  have mat : gram ℝ c = diagonal t * gram ℝ b * diagonal t := by
    ext i j
    rw [mul_diagonal,diagonal_mul,gram_apply,gram_apply,eq,eq,real_inner_smul_left,
      real_inner_smul_right]
    ring
  have v := volume c
  rw [mat,det_mul,det_mul,det_diagonal,← volume b] at v
  have hp := Finset.prod_pos (s:=univ) (fun i _ => ht i)
  have h := (full_top (M:=span ℤ (Set.range b))).vol_pos
  have e : vol (span ℤ (Set.range c)) ⊤ =
      vol (span ℤ (Set.range b)) ⊤ * ∏ i, t i := by
    apply (sq_eq_sq₀ (full_top.vol_pos.le) (mul_pos h hp).le).mp
    rw [v]
    ring
  have ec : lattice b t = span ℤ (Set.range c) := by rw [lattice,← funext eq]
  rw [ec,cost,e,Real.logb_mul h.ne' hp.ne',Real.logb_prod _ _ (fun i _ => (ht i).ne'),cost]

end Persistence.Smith
