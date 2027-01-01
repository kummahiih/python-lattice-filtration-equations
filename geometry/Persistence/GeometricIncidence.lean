import Persistence.FourSpace
import Persistence.Mixed
import Persistence.FiniteIncidence
import Persistence.Failure

/-! CCXXX §6.1. The actual four-space hypothesis for the minimal primal
sections and the annihilators of minimal dual sections. -/
noncomputable section
namespace Persistence.FiniteIncidence
open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {δ : ℝ} {p : ℕ} [Fact p.Prime]

def Allowance (r : ℕ) (δ : ℝ) :=
  0 ≤ δ ∧ (2 ≤ r → (5 * (r : ℝ) - 4) * δ < 6 * cTwo)

def effective (r : ℕ) (δ : ℝ) := if 2 ≤ r then δ else 0

variable {r : ℕ}

theorem Allowance.pos (a : Allowance r δ) : 0 ≤ effective r δ := by
  unfold effective
  split
  · exact a.1
  · exact le_rfl

theorem Allowance.small (a : Allowance r δ) : (r : ℝ) * effective r δ < 1 := by
  unfold effective
  split
  next b =>
    have t : (r : ℝ) * δ ≤ (5 * (r : ℝ) - 4) * δ :=
      mul_le_mul_of_nonneg_right (by linarith [(show (2:ℝ) ≤ r by exact_mod_cast b)]) a.1
    linarith only [t,a.2 b,constants.1,constants.2.1,constants.2.2]
  next => simp

omit [IsZLattice ℝ M] in
theorem lift_sum (h : Normalized M) (a : Allowance (finrank ℝ E) δ)
    (J : Set {U // Minimal M (effective (finrank ℝ E) δ) U}) :
    ∃ U, Gain M (effective (finrank ℝ E) δ) U ∧
      Adaptation.join (sections M p (effective (finrank ℝ E) δ)) J =
        (inside M U).baseChange (ZMod p) := by
  have f : ∀ i : {U // Minimal M (effective (finrank ℝ E) δ) U},
      Minimal M (effective (finrank ℝ E) δ) i.val := fun i => i.property
  exact ⟨_,minimal_join f J,((minimal_exact h f a.pos a.small J).2 p).symm⟩

theorem lift_member (h : Normalized M) (a : Allowance (finrank ℝ E) δ)
    {X : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)}
    (mem : Member (perfectPair M p) (sections M p (effective (finrank ℝ E) δ))
      (sections (dual M) p (effective (finrank ℝ E) δ)) X) :
    ∃ U, Mixed M (effective (finrank ℝ E) δ) U ∧ X = (inside M U).baseChange (ZMod p) := by
  rcases mem with ⟨J,rfl⟩|⟨J,rfl⟩
  · obtain ⟨U,hu,eq⟩ := lift_sum (p := p) h a J
    exact ⟨U,Or.inl hu,eq⟩
  · obtain ⟨U,hu,eq⟩ := lift_sum (p := p) (normalized_dual h) a J
    refine ⟨Uᗮ,Or.inr (by rwa [orthogonal_orthogonal]),?_⟩
    rw [eq,reduction_orthogonal hu.1 Fact.out]


/-- Four arbitrary partial sums on either side, with the dual side
transported by the reduced integral pairing. No basis input. -/
theorem geometric_four (h : Normalized M) (a : Allowance (finrank ℝ E) δ)
    (F : Fin 4 → Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (hf : ∀ i, Member (perfectPair M p) (sections M p (effective (finrank ℝ E) δ))
      (sections (dual M) p (effective (finrank ℝ E) δ)) (F i)) : Adapted F := by
  choose U hu eq using fun i => lift_member h a (hf i)
  rw [funext eq]
  have full := fun i => (hu i).full
  by_cases r : 2 ≤ finrank ℝ E
  · have cut : (5 * (finrank ℝ E : ℝ) - 4) * effective (finrank ℝ E) δ < 6 * cTwo := by
      simpa only [effective,ite_eq_left r] using a.2 r
    have t : Triples U := fun i j k => mixed_triple h a.pos r cut (hu i) (hu j) (hu k)
    exact (four_of_triples h full (by simp) t
      (fun i => (hu i).cost_lt h a.pos r cut)).2 p
  have cheap (i) : cost M (U i) < cTwo := by
    rcases hu i with u|u
    · exact u.upper.trans_lt (by simp only [effective,ite_eq_right r,zero_mul]; exact constants.1)
    · rw [← normalized_dual_cost h (full i)]
      exact u.upper.trans_lt (by simp only [effective,ite_eq_right r,zero_mul]; exact constants.1)
  exact (four_subspaces h full (by simp) cheap).2.2 p

theorem geometric_change (h : Normalized M) (a : Allowance (finrank ℝ E) δ)
    (e : Coord p (finrank ℝ E) (ZMod p ⊗[ℤ] M)) :
    ∃ c, Ordering.Joint
      (family e (sections M p (effective (finrank ℝ E) δ)))
      (family (dualCoord e (perfectPair M p)) (sections (dual M) p (effective (finrank ℝ E) δ))) c :=
  Ordering.two_sided_change (prime p)
    ((four e _ _ _ (geometric_four h a)).incidence (prime p))
    (nonzero_sections _ _) (nonzero_sections _ _)


theorem Allowance.half (a : Allowance r δ) (b : 2 ≤ r) : (r : ℝ) * δ < 1 / 2 := by
  have t : 3 * ((r : ℝ) * δ) ≤ (5 * (r : ℝ) - 4) * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(show (2:ℝ) ≤ r by exact_mod_cast b)]) a.1
  linarith only [t,a.2 b,constants.1,constants.2.1,constants.2.2]

theorem Allowance.smaller {s : ℕ} (a : Allowance r δ) (le : s ≤ r) : Allowance s δ := by
  refine ⟨a.1,fun hs => lt_of_le_of_lt ?_ (a.2 (hs.trans le))⟩
  exact mul_le_mul_of_nonneg_right (by linarith [(show (s : ℝ) ≤ r by exact_mod_cast le)]) a.1

omit [Fact p.Prime] in
theorem Allowance.prime_bound (a : Allowance r δ) (hp : p.Prime)
    (lt : δ < Real.logb 2 p) : (r : ℝ) * δ < Real.logb 2 p := by
  by_cases b : 2 ≤ r
  · have l : (1:ℝ) ≤ Real.logb 2 p := by
      have u : (1:ℝ) < 2 := by norm_num
      rw [← Real.logb_self_eq_one u]
      exact (Real.logb_le_logb u (by norm_num) (by exact_mod_cast hp.pos)).mpr
        (by exact_mod_cast hp.two_le)
    linarith only [a.half b,l]
  have u : (r : ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right u a.1) lt

omit [DiscreteTopology M] [IsZLattice ℝ M] in
/-- At rank one the only nonzero witness is the full lattice, of cost zero. -/
theorem effective_hit (h : Normalized M)
    {θ : ℝ} (le : θ ≤ δ) {W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)}
    (hit : MinimalHit M θ W) : ∃ i, sections M p (effective (finrank ℝ E) δ) i ≤ W := by
  obtain ⟨U,hu,inc⟩ := hit
  by_cases b : 2 ≤ finrank ℝ E
  · rw [effective,ite_eq_left b]
    exact sections_mono W le ⟨⟨U,hu⟩,inc⟩
  · rw [effective,ite_eq_right b]
    have eq : U = ⊤ := by
      by_contra ne
      have l := finrank_lt_finrank_of_lt hu.2.1
      have m := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
      rw [finrank_bot] at l
      rw [finrank_top] at m
      omega
    exact sections_mono W (le_refl 0) ⟨⟨U, hu.1,hu.2.1, by rw [eq,h.unit,zero_mul],
      fun I _ nz lt => by
        have l := finrank_lt_finrank_of_lt nz
        have m := finrank_lt_finrank_of_lt lt
        rw [finrank_bot] at l
        rw [eq,finrank_top] at m
        omega⟩,inc⟩

end Persistence.FiniteIncidence
