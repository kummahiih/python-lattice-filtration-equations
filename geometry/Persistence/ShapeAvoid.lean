import Persistence.MeanEqualities
import Persistence.TransferFlags

/-!
CCXXIX §8.1. Equality with the word bound avoiding a fully lost left
grade before the right grade starts. The only possible extra failures
come from proper sections, in the dual on the left and on the right
grade itself. All sections are tested on actual internal chains.
-/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence Adaptation LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple rankList Count)
open Split (Walk multiple)
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {p d : ℕ} [Fact p.Prime] {δ : ℝ}

private theorem clear_proper (norm : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (proper : finrank (ZMod p) W < finrank ℝ E)
    (good : ∀ U, Full M U → ⊥ < U → U < ⊤ → (finrank ℝ U:ℝ) * δ < cost M U) :
    δ < outgoing (preimageGrade W) ⊥ := by
  by_contra! fail
  obtain ⟨U,hu,nz,price,inc⟩ := (cheap_residual norm Fact.out W rank pos cut).mp fail
  have sm := (finrank_mono inc).trans_lt proper
  rw [reduction_rank hu Fact.out] at sm
  have lt : U < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; rw [finrank_top] at sm; exact sm.false)
  rw [mul_comm] at price
  exact (good U hu nz lt).not_ge price

variable (z : Profile M d)

private def visited (L : ChainTuple p z.width) (i : Fin d) (t : ℕ) :=
  residualSpace ((z.basis i).baseChange (ZMod p)).equivFun (observe (prime p) (L i)) t

private theorem left_test (i j : Fin d) (adj : j.val = i.val+1)
    (L : ChainTuple p z.width) (t : ℕ) :
    z.alpha L i t < z.mean j ↔
      Real.logb 2 p - z.gap i < outgoing (preimageGrade (annihilator (z.visited L i t))) ⊥ := by
  have m : slope (z.grade i) ⊥ ⊤ = z.mean i :=
    onBlock_mean (z.full _) (z.full _) (z.step i).le
  rw [z.gap_at i j adj,dual_endpoint Fact.out (z.positive i),alpha,localGrade,
    observed_incoming _ _ _ (z.width_pos i),m,visited]
  constructor <;> intro e <;> linarith

private theorem right_test (i j : Fin d) (adj : j.val = i.val+1)
    (L : ChainTuple p z.width) (t : ℕ) :
    z.mean i + Real.logb 2 p < z.beta L j t ↔
      Real.logb 2 p - z.gap i < outgoing (preimageGrade (z.visited L j t)) ⊥ := by
  have m : slope (z.grade j) ⊥ ⊤ = z.mean j :=
    onBlock_mean (z.full _) (z.full _) (z.step j).le
  rw [z.gap_at i j adj,beta,localGrade,observed_outgoing _ _ _ (z.width_pos j),m,visited]
  constructor <;> intro e <;> linarith

private theorem visit_section (i : Fin d) {U : Submodule ℝ (z.piece i)}
    (hu : Full (z.normalized i) U) :
    ∃ L : ChainTuple p z.width, z.visited L i (z.width i - finrank ℝ U) =
      (inside (z.normalized i) U).baseChange (ZMod p) := by
  have le : finrank ℝ U ≤ z.width i := U.finrank_le
  obtain ⟨K,hK⟩ := Payment.residual_exists ((z.basis i).baseChange (ZMod p)).equivFun
    ((inside (z.normalized i) U).baseChange (ZMod p)) (Nat.sub_le (z.width i) (finrank ℝ U))
    (by rw [reduction_rank hu Fact.out]; omega)
  let Y : ChainTuple p z.width := fun _ => chainOf (AdaptiveFlags.GL.identity _ _)
  refine ⟨Function.update Y i K,?_⟩
  rw [visited,Function.update_self]
  exact hK

private theorem section_price (norm : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    {W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)} (pass : δ < outgoing (preimageGrade W) ⊥)
    {U : Submodule ℝ E} (hu : Full M U) (nz : ⊥ < U)
    (inc : (inside M U).baseChange (ZMod p) ≤ W) : (finrank ℝ U:ℝ) * δ < cost M U := by
  by_contra! low
  rw [mul_comm] at low
  exact pass.not_ge ((cheap_residual norm Fact.out W rank pos cut).mpr ⟨U,hu,nz,low,inc⟩)

/-- The residual of the orthogonal complement sees the dual section
in its annihilator before the last left drop. On the right a proper
section occurs as a residual after at least one drop. -/
private theorem avoid_criterion (h : z.Exact) (i j : Fin d) (adj : j.val = i.val+1)
    (v : vulnerable p z.gap i)
    (cut : (max (z.width i) (z.width j) : ℝ) * (Real.logb 2 p - z.gap i) < Real.logb 2 p) :
    (∀ L : ChainTuple p z.width,
      z.alpha L i (z.width i-1) < z.mean j ∧ z.mean i + Real.logb 2 p < z.beta L j 1) ↔
    (∀ U, Full (dual (z.normalized i)) U → ⊥ < U → U < ⊤ →
      (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (dual (z.normalized i)) U) ∧
    (∀ U, Full (z.normalized j) U → ⊥ < U → U < ⊤ →
      (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (z.normalized j) U) := by
  have pos : 0 ≤ Real.logb 2 p - z.gap i := sub_nonneg.mpr v
  have ci : z.width i * (Real.logb 2 p - z.gap i) < Real.logb 2 p :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) pos).trans_lt cut
  have cj : z.width j * (Real.logb 2 p - z.gap i) < Real.logb 2 p :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) pos).trans_lt cut
  have ni := normalized_dual (z.semistable h i)
  have nj := z.semistable h j
  constructor
  · intro test
    constructor
    · intro U hu nz lt
      have comp : Full (z.normalized i) Uᗮ := by simpa only [dual_dual] using hu.dual
      obtain ⟨L,eq⟩ := z.visit_section (p:=p) i comp
      have r : 0 < finrank ℝ Uᗮ := by
        have a := finrank_lt_finrank_of_lt lt
        rw [finrank_top] at a
        have b := U.finrank_add_finrank_orthogonal
        omega
      have alpha := (z.alpha_mono L i (z.width i - finrank ℝ Uᗮ) (z.width i-1)
        (Nat.sub_le_sub_left r _) (Nat.sub_le _ _)).trans_lt (test L).1
      have pass := (z.left_test i j adj L _).mp alpha
      rw [eq] at pass
      apply section_price ni (z.positive i) pos ci pass hu nz
      intro x hx
      rw [annihilator,mem_comap,mem_dualAnnihilator]
      intro y hy
      have orth := reduction_orthogonal_le (M:=z.normalized i) p U hy
      rw [mem_dualCoannihilator] at orth
      exact orth _ ⟨x,hx,rfl⟩
    intro U hu nz lt
    obtain ⟨L,eq⟩ := z.visit_section (p:=p) j hu
    have r : finrank ℝ U < z.width j := by
      simpa only [finrank_top] using finrank_lt_finrank_of_lt lt
    have beta := (test L).2.trans_le (z.beta_mono L j 1 (z.width j - finrank ℝ U)
      (by omega) (Nat.sub_le _ _))
    exact section_price nj (z.positive j) pos cj ((z.right_test i j adj L _).mp beta) hu nz eq.ge
  rintro ⟨left,right⟩ L
  rw [z.left_test i j adj L,z.right_test i j adj L]
  constructor
  · apply clear_proper ni (z.positive i) pos ci _ _ left
    have e : finrank (ZMod p) (annihilator (z.visited L i (z.width i-1))) = z.width i-1 :=
      dual_rank _ (perfectPair (z.normalized i) p) _ (Nat.sub_le _ _)
    rw [e]
    exact Nat.sub_lt (z.width_pos _) Nat.one_pos
  apply clear_proper nj (z.positive j) pos cj _ _ right
  rw [visited,residual_rank _ _ (z.width_pos j)]
  exact Nat.sub_lt (z.width_pos _) Nat.one_pos

/-- Equality in the avoidance bound is equivalent to strict section
costs on the two indicated sides at every vulnerable boundary. -/
theorem shape_avoid_iff (h : z.Exact) (p : ℕ) [Fact p.Prime]
    (small : ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
      (max (z.width i) (z.width j) : ℝ) * (Real.logb 2 p - z.gap i) < Real.logb 2 p) :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      ((a:ℚ)/f = scheduleProbability p (rankList z.width) (z.avoids p) ↔
      ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
      (∀ U, Full (dual (z.normalized i)) U → ⊥ < U → U < ⊤ →
        (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (dual (z.normalized i)) U) ∧
      (∀ U, Full (z.normalized j) U → ⊥ < U → U < ⊤ →
        (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (z.normalized j) U)) := by
  obtain ⟨a,f,all,pos,pass,_,_,eq⟩ := z.local_equalities h p
  refine ⟨a,f,all,pos,pass,eq.trans ?_⟩
  exact ⟨fun ok i j adj v => (z.avoid_criterion h i j adj v (small i j adj v)).mp (ok i j adj v),
    fun ok i j adj v => (z.avoid_criterion h i j adj v (small i j adj v)).mpr (ok i j adj v)⟩

theorem shape_avoid (h : z.Exact) (p : ℕ) [Fact p.Prime]
    (small : ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
      (max (z.width i) (z.width j) : ℝ) * (Real.logb 2 p - z.gap i) < Real.logb 2 p)
    (good : ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
      (∀ U, Full (dual (z.normalized i)) U → ⊥ < U → U < ⊤ →
        (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (dual (z.normalized i)) U) ∧
      (∀ U, Full (z.normalized j) U → ⊥ < U → U < ⊤ →
        (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) < cost (z.normalized j) U)) :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      (a:ℚ)/f = scheduleProbability p (rankList z.width) (z.avoids p) := by
  obtain ⟨a,f,all,pos,pass,eq⟩ := z.shape_avoid_iff h p small
  exact ⟨a,f,all,pos,pass,eq.mpr good⟩

private theorem stable_dual (norm : Normalized M) :
    (∀ U, Full (dual M) U → ⊥ < U → U < ⊤ → 0 < cost (dual M) U) ↔
    (∀ U, Full M U → ⊥ < U → U < ⊤ → 0 < cost M U) := by
  have limits (U : Submodule ℝ E) (nz : ⊥ < U) (lt : U < ⊤) : ⊥ < Uᗮ ∧ Uᗮ < ⊤ :=
    ⟨bot_lt_iff_ne_bot.mpr (mt orthogonal_eq_bot_iff.mp lt.ne),
      lt_top_iff_ne_top.mpr (mt (orthogonal_eq_top_iff U).mp nz.ne')⟩
  constructor
  · intro test U hu nz lt
    rw [← normalized_dual_cost norm hu]
    exact test _ hu.dual (limits U nz lt).1 (limits U nz lt).2
  intro test U hu nz lt
  have comp : Full M Uᗮ := by simpa only [dual_dual] using hu.dual
  have cost_eq := normalized_dual_cost norm comp
  rw [orthogonal_orthogonal] at cost_eq
  exact (test _ comp (limits U nz lt).1 (limits U nz lt).2).trans_eq cost_eq.symm

/-- At zero allowance, the maximizing profiles are exactly those with
stable normalized grades on every incident side. -/
theorem shape_avoid_zero (h : z.Exact) (p : ℕ) [Fact p.Prime]
    (zero : ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i → z.gap i = Real.logb 2 p) :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      ((a:ℚ)/f = scheduleProbability p (rankList z.width) (z.avoids p) ↔
        ∀ i j : Fin d, j.val = i.val+1 → vulnerable p z.gap i →
          (∀ U, Full (z.normalized i) U → ⊥ < U → U < ⊤ → 0 < cost (z.normalized i) U) ∧
          (∀ U, Full (z.normalized j) U → ⊥ < U → U < ⊤ → 0 < cost (z.normalized j) U)) := by
  obtain ⟨a,f,all,pos,pass,eq⟩ := z.shape_avoid_iff h p (by
    intro i j adj v
    rw [zero i j adj v,sub_self,mul_zero]
    exact Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  refine ⟨a,f,all,pos,pass,eq.trans ?_⟩
  refine forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun adj => forall_congr' fun v => ?_
  simp only [zero i j adj v,sub_self,mul_zero]
  exact and_congr_left' (stable_dual (z.semistable h i))

end Persistence.Profile
