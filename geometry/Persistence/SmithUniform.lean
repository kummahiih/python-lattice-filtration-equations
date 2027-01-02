import Persistence.SmithOrbit

/-! CCXXIX §7.1. The adverse placement for uniform semistability
depends on the tested section. The criterion allows equality. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {d : ℕ} {t : Fin d → ℝ}

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem Over.total_cost (o : Over M N t) (h : Factors t) :
    cost N ⊤ = cost M ⊤ + smallest t d := by
  obtain ⟨b,hb,hn⟩ := o
  have eq : univ.filter (fun i : Fin d => i.val < d) = univ := by ext; simp
  rw [← hn,← hb,total b h.pos,smallest,eq]
  rfl

theorem adverse_section (size : finrank ℝ E = d) (h : Factors t)
    (hu : Full M U) (lo : ⊥ < U) :
    ∃ N, Over M N t ∧ cost N U = cost M U + smallest t (finrank ℝ U) := by
  obtain ⟨N,o,_,eq⟩ := placement_le size h full_bot full_bot hu le_rfl bot_le
  obtain ⟨disc,lat⟩ := o.valid h
  have e : dim (⊥ : Submodule ℝ E) = 0 := by simp [dim]
  simp only [lowerMean,slope,cost_bot,finrank_bot,Nat.sub_zero,e,sub_zero] at eq
  rw [← add_div,div_left_inj' (dim_pos lo).ne'] at eq
  exact ⟨N,o,eq⟩

theorem uniform_log (size : finrank ℝ E = d) (h : Factors t) :
    (∀ N, Over M N t → Semistable N) ↔
    ∀ U, Full M U → ⊥ < U → U < ⊤ →
      (cost M ⊤ + smallest t d) * dim U ≤
        (cost M U + smallest t (finrank ℝ U)) * dim (⊤ : Submodule ℝ E) := by
  constructor
  · intro test U hu lo hi
    obtain ⟨N,o,eq⟩ := adverse_section size h hu lo
    obtain ⟨disc,lat⟩ := o.valid h
    have pos := finrank_lt_finrank_of_lt (lo.trans_le le_top)
    rw [finrank_bot,finrank_top,size] at pos
    have r := semistable_iff.mp (test N o) U ((o.full h ⟨0,pos⟩).mp hu) lo hi
    rwa [eq,o.total_cost h] at r
  intro test N o
  obtain ⟨disc,lat⟩ := o.valid h
  apply semistable_iff.mpr
  intro U hu lo hi
  have pos := finrank_lt_finrank_of_lt (lo.trans_le le_top)
  rw [finrank_bot,finrank_top,size] at pos
  have f := (o.full h ⟨0,pos⟩).mpr hu
  have lower := (subquotient o h full_bot f lo).1
  simp only [finrank_bot,Nat.sub_zero,cost_bot,sub_zero] at lower
  rw [o.total_cost h]
  exact (test U f lo hi).trans (mul_le_mul_of_nonneg_right
    (by linarith only [lower]) (dim_pos (lo.trans_le le_top)).le)

/-- The normalized-volume formulation, with any positive first factor. -/
theorem uniform (size : finrank ℝ E = d) (h : Factors t) (unit : vol M ⊤ = 1) :
    (∀ N, Over M N t → Semistable N) ↔
    ∀ U, Full M U → ⊥ < U → U < ⊤ →
      (2 : ℝ) ^ (dim U / d * smallest t d - smallest t (finrank ℝ U)) ≤ vol M U := by
  rw [uniform_log size h]
  have zero : cost M ⊤ = 0 := by rw [cost,unit,Real.logb_one]
  have top : dim (⊤ : Submodule ℝ E) = d := by rw [dim,finrank_top,size]
  refine forall_congr' fun U => forall_congr' fun hu =>
    forall_congr' fun lo => forall_congr' fun _ => ?_
  have n : (0 : ℝ) < d := top ▸ dim_pos (lo.trans_le le_top)
  rw [zero,zero_add,top,← Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hu.vol_pos,
    sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ n,mul_comm (dim U),cost]
end Persistence.Smith
