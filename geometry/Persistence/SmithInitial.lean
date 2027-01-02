import Persistence.EscapeSupport

/-! CCXXIX §3.2. Diagonalize a genuine full-rank inclusion, taking
absolute values in the integral basis. The initial diagonal is positive
but has not yet been put in divisibility order. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {d : ℕ}

omit [InnerProductSpace ℝ E] in
private theorem unsigned {x y : Fin d → E} (sign : ∀ i, x i = y i ∨ x i = -y i) :
    span ℤ (Set.range x) = span ℤ (Set.range y) := by
  apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · have mem : y i ∈ span ℤ (Set.range y) := subset_span (Set.mem_range_self i)
    rcases sign i with eq|eq
    · rwa [eq]
    rw [eq]
    exact (span ℤ (Set.range y)).neg_mem mem
  have mem : x i ∈ span ℤ (Set.range x) := subset_span (Set.mem_range_self i)
  rcases sign i with eq|eq
  · rwa [eq] at mem
  rwa [eq,Submodule.neg_mem_iff] at mem

/-- Removing the common denominator recovers the original lattice,
including factors smaller than one. -/
theorem Over.unscale {ι : Type} {t : ι → ℝ} {q : ℚ}
    (orbit : Over M (dilate (q:ℝ) N) t) (pos : 0 < q) :
    Over M N (fun i => t i / (q:ℝ)) := by
  obtain ⟨b,hb,eq⟩ := orbit
  have pq : 0 < (q:ℝ) := by exact_mod_cast pos
  refine ⟨b,hb,?_⟩
  calc
    _ = dilate (q:ℝ)⁻¹ (lattice b t) := by
      rw [dilate,lattice,lattice,Submodule.map_span,← Set.range_comp]
      simp [Function.comp_def,div_eq_inv_mul,mul_smul]
    _ = N := by rw [eq,← Escape.mul_dilate,inv_mul_cancel₀ pq.ne',Escape.one_dilate]

variable [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N]

theorem initial (size : finrank ℝ E = d) (le : N ≤ M) :
    ∃ v : Fin d → ℕ, (∀ i, 0 < v i) ∧ Over M N (fun i => (v i : ℝ)) := by
  let e := comapSubtypeEquivOfLe le
  have rank : finrank ℤ (N.comap M.subtype) = finrank ℤ M :=
    e.finrank_eq.trans ((ZLattice.rank ℝ N).trans (ZLattice.rank ℝ M).symm)
  let a := finBasisOfFinrankEq ℤ M ((ZLattice.rank ℝ M).trans size)
  let b := smithNormalFormTopBasis a rank
  let c := (smithNormalFormBotBasis a rank).map e
  let t := smithNormalFormCoeffs a rank
  have eq (i : Fin d) : (c i : E) = t i • (b i : E) :=
    congrArg Subtype.val (smithNormalFormBotBasis_def a rank i)
  refine ⟨fun i => (t i).natAbs,fun i =>
    Int.natAbs_pos.mpr (smithNormalFormCoeffs_ne_zero a rank i),
    b.ofZLatticeBasis ℝ M,b.ofZLatticeBasis_span ℝ M,?_⟩
  refine Eq.trans ?_ (c.ofZLatticeBasis_span ℝ N)
  apply unsigned
  intro i
  dsimp only
  rw [Basis.ofZLatticeBasis_apply,Basis.ofZLatticeBasis_apply,eq,
    ← Int.cast_natCast,Int.natCast_natAbs,Int.cast_smul_eq_zsmul]
  rcases abs_choice (t i) with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h,neg_smul])

/-- Any commensurable pair admits positive rational diagonal entries
with one common denominator. -/
theorem initial_rational (size : finrank ℝ E = d) (rel : Escape.Related M N) :
    ∃ (q : ℚ) (v : Fin d → ℕ), 0 < q ∧ (∀ i, 0 < v i) ∧
      Over M N (fun i => (v i : ℝ) / (q:ℝ)) := by
  obtain ⟨_,q,hq,d⟩ := rel
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have := dilate_lattice N (by exact_mod_cast hq : 0 < (q:ℝ))
  obtain ⟨v,p,orbit⟩ := initial size d.upper
  exact ⟨q,v,hq,p,orbit.unscale hq⟩

end Persistence.Smith
