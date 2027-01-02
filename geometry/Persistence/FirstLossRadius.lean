import Persistence.SimplexFree
import Persistence.HyperplaneBound

/-!
CCXXX §§8–9. The geometric infimum is taken over actual normalized
grades, sections and independent primitive vectors. Neither an integral
basis nor a minimizing configuration is required in its definition.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {k n : ℕ} {v : Fin k → M} {δ : ℝ}

structure Config (n : ℕ) (v : Fin k → M) (U : Submodule ℝ E) (δ : ℝ) : Prop where
  lower : 1 < k
  upper : k ≤ n
  rank : finrank ℝ E = k
  normal : Normalized M
  independent : LinearIndependent ℝ (fun i => (v i : E))
  primitive : ∀ i, inside M (ℝ ∙ (v i : E)) = ℤ ∙ v i
  short : ∀ i, Real.logb 2 ‖(v i : E)‖ ≤ δ
  full : Full M U
  nonzero : ⊥ < U
  miss : ∀ i, (v i : E) ∉ U
  price : cost M U ≤ δ * dim U

/-- Feasible upper bounds for the maximum in CCXXX §8. -/
def feasible (n : ℕ) : Set ℝ :=
  {δ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
    (k : ℕ) (v : Fin k → M) (U : Submodule ℝ E), Config n v U δ}

def rho (n : ℕ) := sInf (feasible n)

theorem Config.mem (c : Config n v U δ) : δ ∈ feasible n :=
  ⟨E,_,_,_,_,_,M,inferInstance,inferInstance,k,v,U,c⟩

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem Config.nonneg (c : Config n v U δ) : 0 ≤ δ := by
  have pos := dim_strict c.nonzero
  simp only [dim,finrank_bot,Nat.cast_zero] at pos
  exact nonneg_of_mul_nonneg_left ((c.normal.nonneg c.full).trans c.price) pos

theorem bounded (n : ℕ) : (0:ℝ) ∈ lowerBounds (feasible n) := by
  rintro δ ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩
  exact c.nonneg

theorem Config.bound (c : Config n v U δ) : rho n ≤ δ :=
  csInf_le ⟨_,bounded n⟩ c.mem

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem Config.length (c : Config n v U δ) (i : Fin k) : ‖(v i : E)‖ ≤ 2 ^ δ := by
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (norm_pos_iff.mpr (c.independent.ne_zero i)) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact c.short i

omit [IsZLattice ℝ M] in
theorem Config.hyperplane (c : Config n v U δ) (codim : finrank ℝ U + 1 = k) :
    Deformation.threshold k ≤ δ ∧
    (δ = Deformation.threshold k → WallConfiguration M (fun i => (v i : E)) U) := by
  have hyp : Hyperplane M (fun i => (v i : E)) U (2 ^ δ) := by
    refine ⟨by rw [Fintype.card_fin]; exact c.lower,fun i => (v i).property,c.independent,c.length,
      c.full,?_,by simpa using codim,c.miss,?_⟩
    · have top : span ℝ (Set.range fun i => (v i : E)) = ⊤ :=
        eq_top_of_finrank_eq (by rw [finrank_span_eq_card c.independent,Fintype.card_fin,c.rank])
      rw [top]
      exact le_top
    rw [Fintype.card_fin,← codim,Nat.add_sub_cancel,
      ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) c.full.vol_pos (by positivity),
      Real.logb_pow,Real.logb_rpow (by norm_num) (by norm_num),mul_comm]
    exact c.price
  simpa only [Fintype.card_fin,Real.logb_rpow (by norm_num : (0:ℝ) < 2)
    (by norm_num)] using hyp.sharp c.normal

omit [MeasurableSpace E] [BorelSpace E] in
private theorem basis_primitive (b : Basis (Fin k) ℤ M) (i : Fin k) :
    inside M (ℝ ∙ (b i : E)) = ℤ ∙ b i := by
  simpa only [Set.image_singleton,Basis.ofZLatticeBasis_apply] using inside_coordinate M b {i}

theorem wall_config (hk : 1 < k) (kn : k ≤ n) :
    Config n (Deformation.basis hk (Deformation.wall_pos hk).le)
      (Deformation.plane k (Deformation.wall k)) (Deformation.threshold k) := by
  let : Fact (1 < k) := ⟨hk⟩
  have ht := (Deformation.wall_pos hk).le
  let : Fact (0 ≤ Deformation.wall k) := ⟨ht⟩
  obtain ⟨pos,cost⟩ := Deformation.plane_cheap hk
  refine ⟨hk,kn,finrank_euclideanSpace_fin,
    Deformation.normalized hk ht (Deformation.wall_le_one hk),?_,basis_primitive _,?_,
    Deformation.plane_full hk ht,pos,?_,cost.le⟩
  · simpa only [Deformation.basis_apply] using Deformation.independent hk ht
  · intro i
    rw [Deformation.basis_apply,Deformation.line_log hk]
  intro i
  rw [Deformation.basis_apply]
  exact Deformation.outside_plane ht i

theorem simplex_config [NeZero k] (hk : 1 < k) (kn : k ≤ n) :
    Config n (Payment.vertexBasis k) (Simplex.line (Fin.last k)) (circuitConstant k) := by
  let b := Payment.vertexBasis k
  have li : LinearIndependent ℝ (fun i => (b i : Simplex.space k)) := by
    rw [show (fun i => (b i : Simplex.space k)) = b.ofZLatticeBasis ℝ (Simplex.lattice k) from
      funext fun i => (b.ofZLatticeBasis_apply ℝ _ i).symm]
    exact Basis.linearIndependent _
  have ne := Simplex.nonzero (Fin.last k)
  obtain ⟨hu,price⟩ := Simplex.line_cost (Fin.last k)
  refine ⟨hk,kn,Simplex.dimension _,Simplex.normalized _,li,basis_primitive _,?_,hu,
    bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp ne),?_,?_⟩
  · intro i
    rw [Payment.vertex_length,Simplex.radius,Real.logb_rpow (by norm_num) (by norm_num)]
  · intro i hi
    apply li.ne_zero i
    have mem : (b i : Simplex.space k) ∈ (⊥ : Submodule ℝ (Simplex.space k)) := by
      unfold b
      unfold Payment.vertexBasis at hi ⊢
      rw [Basis.reindex_apply,(Simplex.deletion_basis _).choose_spec] at hi ⊢
      let e : (Finset.univ.erase (Fin.last k)) ≃ Fin k :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe,Simplex.erase_card,Fintype.card_fin])
      let j := e.symm i
      rw [← Simplex.distinct hk (Finset.mem_erase.mp j.property).1]
      exact ⟨mem_span_singleton_self _,hi⟩
    exact mem
  rw [price,dim,Simplex.line,finrank_span_singleton ne,Nat.cast_one,mul_one]

theorem upper_bounds (hk : 1 < k) (kn : k ≤ n) :
    0 ≤ rho n ∧ rho n ≤ Deformation.threshold k ∧ rho n ≤ circuitConstant k := by
  let : NeZero k := ⟨by omega⟩
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ Deformation.wall k) := ⟨(Deformation.wall_pos hk).le⟩
  have wall := wall_config hk kn
  exact ⟨le_csInf ⟨_,wall.mem⟩ (bounded n),wall.bound,(simplex_config hk kn).bound⟩

end Persistence.FirstLoss
