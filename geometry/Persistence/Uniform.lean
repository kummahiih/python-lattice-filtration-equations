import Persistence.Finiteness

/-!
CCXXIX Theorem 7.1, the modulus interval. For each tested section
keep exactly that section and multiply the projected lattice by m.
The modifying lattice depends on the tested span, unlike the single
lattice controlling both adjacent slopes at a fixed cut in §3.
-/
noncomputable section
namespace Persistence
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U : Submodule ℝ E} {m : ℕ}

/-- Every nonzero rational section has at least the ambient mean slope. -/
def Semistable (M : Submodule ℤ E) : Prop :=
  ∀ U, Full M U → ⊥ < U → slope M ⊥ ⊤ ≤ slope M ⊥ U

theorem dim_pos (h : ⊥ < U) : 0 < dim U := by
  simpa [dim] using dim_strict h

theorem semistable_iff [DiscreteTopology M] :
    Semistable M ↔ ∀ U, Full M U → ⊥ < U → U < ⊤ →
      cost M ⊤ * dim U ≤ cost M U * dim (⊤ : Submodule ℝ E) := by
  have cmp (U : Submodule ℝ E) (lo : ⊥ < U) :
      slope M ⊥ ⊤ ≤ slope M ⊥ U ↔
      cost M ⊤ * dim U ≤ cost M U * dim (⊤ : Submodule ℝ E) := by
    have e : dim (⊥ : Submodule ℝ E) = 0 := by simp [dim]
    simp only [slope,cost_bot,e,sub_zero]
    exact div_le_div_iff₀ (dim_pos (lo.trans_le le_top)) (dim_pos lo)
  constructor
  · exact fun h U hu lo _ => (cmp U lo).mp (h U hu lo)
  · intro test U hu lo
    rcases (le_top : U ≤ ⊤).eq_or_lt with e|hi
    · rw [e]
    exact (cmp U lo).mpr (test U hu lo hi)

/-- The placement fixing a given section and scaling the quotient. -/
def fixSection (M : Submodule ℤ E) (U : Submodule ℝ E) (m : ℕ) :=
  sect M U ⊔ M.map (m • (LinearMap.id : E →ₗ[ℤ] E))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fixSection_between (M : Submodule ℤ E) (U : Submodule ℝ E) (hm : 0 < m) :
    Between M (fixSection M U m) m := by
  refine ⟨hm, fun x hx => mem_sup_right ⟨x,hx,rfl⟩, sup_le inf_le_left ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact M.toAddSubgroup.nsmul_mem hx m

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fixSection_slice (M : Submodule ℤ E) (U : Submodule ℝ E) (hm : 0 < m) :
    slice (fixSection M U m) U = slice M U := by
  have d := fixSection_between M U hm
  ext x
  exact ⟨fun h => d.upper h, fun h => mem_sup_left (show x.val ∈ sect M U from ⟨h,x.2⟩)⟩

theorem fixSection_projection (M : Submodule ℤ E) (U : Submodule ℝ E) (hm : 0 < m) :
    ∀ x ∈ fixSection M U m, ∃ y ∈ M, proj U y = (m : ℝ)⁻¹ • proj U x := by
  intro x hx
  obtain ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hx
  refine ⟨y,hy,?_⟩
  change proj U y = (m : ℝ)⁻¹ • proj U (u + m • y)
  rw [map_add, proj_zero.mpr hu.2, zero_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (Nat.cast_pos.mpr hm).ne']

variable [DiscreteTopology M] [IsZLattice ℝ M]

/-- The adverse modification actually attains the largest increase
on the projected quotient and zero increase on the section. -/
theorem fixSection_cost (hu : Full M U) (hm : 0 < m) :
    cost (fixSection M U m) U = cost M U ∧
    cost (fixSection M U m) ⊤ = cost M ⊤ +
      Real.logb 2 m * (dim (⊤ : Submodule ℝ E) - dim U) := by
  have d := fixSection_between M U hm
  have := discrete_sub d.upper
  have eq : cost (fixSection M U m) U = cost M U := by
    rw [cost, vol, fixSection_slice M U hm]
    rfl
  have hi := (d.bounds hu full_top le_top).2
  have lo := compare (d.full.mp hu) (d.full.mp full_top) le_top (fun _ => d.full.mpr)
    (inv_pos.mpr (Nat.cast_pos.mpr hm)) (fun x hx => fixSection_projection M U hm x hx.1)
  rw [Real.logb_inv] at lo
  exact ⟨eq,by unfold dim at *; linarith⟩

/-- Scale-invariant form. All intermediate sublattices are tested,
and no section or quotient bounds appear as hypotheses. -/
theorem uniform_log (hm : 0 < m) :
    (∀ N, Between M N m → Semistable N) ↔
    ∀ U, Full M U → ⊥ < U → U < ⊤ →
      (cost M ⊤ + Real.logb 2 m * (dim (⊤ : Submodule ℝ E) - dim U)) * dim U ≤
        cost M U * dim (⊤ : Submodule ℝ E) := by
  constructor
  · intro all U hu lo hi
    have d := fixSection_between M U hm
    have := discrete_sub d.upper
    have s := semistable_iff.mp (all _ d) U (d.full.mp hu) lo hi
    rwa [(fixSection_cost hu hm).1,(fixSection_cost hu hm).2] at s
  · intro test N d
    have := discrete_sub d.upper
    apply semistable_iff.mpr
    intro U hu lo hi
    have k := d.full.mpr hu
    have b := (d.bounds full_bot k bot_le).1
    rw [cost_bot, cost_bot, sub_zero, sub_zero] at b
    have t := (d.bounds k full_top le_top).2
    linarith only [test U k lo hi,
      mul_le_mul_of_nonneg_right t (dim_pos lo).le,
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (dim_mono (le_top : U ≤ ⊤)))]

/-- Theorem 7.1, modulus clause with the real exponent in the chapter. -/
theorem uniform_semistable (unit : vol M ⊤ = 1) (hm : 0 < m) :
    (∀ N, Between M N m → Semistable N) ↔
    ∀ U, Full M U → ⊥ < U → U < ⊤ →
      (m : ℝ) ^ (dim U * (finrank ℝ E - dim U) / finrank ℝ E) ≤ vol M U := by
  rw [uniform_log hm]
  have zero : cost M ⊤ = 0 := by rw [cost,unit,Real.logb_one]
  have top : dim (⊤ : Submodule ℝ E) = finrank ℝ E := by rw [dim,finrank_top]
  refine forall_congr' fun U => forall_congr' fun hu =>
    forall_congr' fun lo => forall_congr' fun _ => ?_
  have n : (0 : ℝ) < finrank ℝ E := top ▸ dim_pos (lo.trans_le le_top)
  rw [zero,zero_add,top,
    ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) hu.vol_pos,
    Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr hm),
    div_mul_eq_mul_div, div_le_iff₀ n, cost]
  ring_nf

/-- Exact integer exponents, retaining the non-strict comparison at equality. -/
theorem uniform_power (unit : vol M ⊤ = 1) (hm : 0 < m) :
    (∀ N, Between M N m → Semistable N) ↔
    ∀ U, Full M U → ⊥ < U → U < ⊤ →
      (m : ℝ) ^ (finrank ℝ U * (finrank ℝ E - finrank ℝ U)) ≤ vol M U ^ finrank ℝ E := by
  rw [uniform_log hm]
  have zero : cost M ⊤ = 0 := by rw [cost,unit,Real.logb_one]
  refine forall_congr' fun U => forall_congr' fun hu =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [zero,zero_add,
    ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (pow_pos hu.vol_pos _),
    Real.logb_pow, Real.logb_pow, Nat.cast_mul, Nat.cast_sub U.finrank_le, dim, finrank_top, dim, cost]
  ring_nf

end Persistence
