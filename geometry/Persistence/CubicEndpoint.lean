import Persistence.FiniteIncidence
import Persistence.Cubic

/-!
CCXXX §6. Coordinate hits are precisely the sufficiently small
endpoint events for a cubic grade. The dual event uses the very same
prefix and integral coordinates as the primal event.
-/

noncomputable section
namespace Persistence.Cubic
open Module Submodule Adaptation FiniteIncidence LatticeFiltration AdaptiveFlags
open scoped TensorProduct RealInnerProductSpace

variable {p n : ℕ} [Fact p.Prime] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {θ : ℝ}

theorem coordinate_iff (S : Vec (Fin p) n → Prop) :
    Hit (coordinates (Fin p) n) S ↔ ∃ i, S (axis i) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hit⟩
    exact ⟨i,hit _ rfl⟩
  · rintro ⟨i,hi⟩
    exact coordinate_hit _ i hi

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem code_axis (b : Basis (Fin n) ℤ M) (i : Fin n) (p : ℕ) [Fact p.Prime] :
    code (b.baseChange (ZMod p)).equivFun (reduce p (b i)) = axis i := by
  have eq : reduce p (b i) = b.baseChange (ZMod p) i :=
    (b.baseChange_apply (ZMod p) i).symm
  funext j
  rw [eq,code_apply,Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · simp [axis,h]
  · simp [axis,h,Ne.symm h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M] in
/-- The annihilator contains the reduction of dual vector i exactly
when every vector in the residual space has coordinate i zero. -/
theorem dual_axis (b : Basis (Fin n) ℤ M) (c : Basis (Fin n) ℤ (dual M))
    (paired : ∀ (x : dual M) i, c.repr x i = integralPair M x (b i))
    (F : Flag (Fin p) n) (k : ℕ) (i : Fin n) :
    reduce p (c i) ∈ Persistence.annihilator (residualSpace (b.baseChange (ZMod p)).equivFun F k) ↔
      AdaptiveFlags.annihilator (F.val k) (axis i) := by
  have eq : reduce p (c i) = c.baseChange (ZMod p) i :=
    (c.baseChange_apply (ZMod p) i).symm
  rw [Persistence.annihilator,mem_comap,mem_dualAnnihilator,eq,dual_mod_basis b c paired]
  let e := (b.baseChange (ZMod p)).equivFun
  have orth (x) : dot (code e x) (axis i) = 0 ↔ (b.baseChange (ZMod p)).dualBasis i x = 0 := by
    rw [dot_axis,code_apply,map_eq_zero_iff _ (ZMod.finEquiv p).symm.injective,Basis.dualBasis_apply]
    rfl
  constructor
  · intro test x hx
    obtain ⟨x,rfl⟩ := (code e).surjective x
    exact (orth x).mpr (test x hx)
  · intro test x hx
    exact (orth x).mp (test _ hx)

omit [Fact p.Prime] in
theorem prime_cut (hp : p.Prime) (pos : 0 ≤ θ) (lt : θ < Real.logb 2 p)
    (small : 2 ≤ n → (n : ℝ) * θ < 1 / 2) : (n : ℝ) * θ < Real.logb 2 p := by
  by_cases r : 2 ≤ n
  · have l : (1:ℝ) ≤ Real.logb 2 p := by
      have u : (1:ℝ) < 2 := by norm_num
      rw [← Real.logb_self_eq_one u]
      exact (Real.logb_le_logb u (by norm_num) (by exact_mod_cast hp.pos)).mpr
        (by exact_mod_cast hp.two_le)
    linarith only [small r,l]
  have u : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right u pos) lt

/-- In a cubic lattice every cheap hit contains an axis. Conversely
a single surviving axis gives an actual section of cost zero. At
rank one the only nonzero witness is the ambient line itself. -/
theorem endpoint (b : Basis (Fin n) ℤ M) (h : Orthonormal ℝ (fun i => (b i : E)))
    (rank : (⊥ : Submodule ℝ E) < ⊤) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M))
    (pos : 0 ≤ θ) (lt : θ < Real.logb 2 p)
    (small : 2 ≤ finrank ℝ E → (finrank ℝ E : ℝ) * θ < 1 / 2) :
    outgoing (preimageGrade W) ⊥ ≤ θ ↔ ∃ i, reduce p (b i) ∈ W := by
  have hp : p.Prime := Fact.out
  rw [cheap_residual (normalized h) hp W rank pos (prime_cut hp pos lt small)]
  constructor
  · rintro ⟨U,hu,nz,bound,sub⟩
    have cutoff : cost M U < 1 / 2 := by
      by_cases r : 2 ≤ finrank ℝ E
      · have d : dim U ≤ finrank ℝ E := by unfold dim; exact_mod_cast U.finrank_le
        rw [mul_comm] at bound
        exact (bound.trans (mul_le_mul_of_nonneg_right d pos)).trans_lt (small r)
      have eq : U = ⊤ := by
        by_contra ne
        have lo := finrank_lt_finrank_of_lt nz
        have hi := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
        rw [finrank_bot] at lo
        rw [finrank_top] at hi
        omega
      rw [eq,(normalized h).unit]
      norm_num
    obtain ⟨i,hi⟩ := contains h hu cutoff nz
    exact ⟨i,sub (tmul_mem_baseChange_of_mem 1 (show b i ∈ inside M U from hi))⟩
  · rintro ⟨i,hi⟩
    obtain ⟨hu,zero⟩ := line h i
    refine ⟨_,hu,bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp (h.ne_zero i)),?_,?_⟩
    · rw [zero,dim]
      positivity
    · rw [line_inside h,baseChange_span,Set.image_singleton,span_singleton_le_iff_mem]
      exact hi

variable (b : Basis (Fin (finrank ℝ E)) ℤ M) (h : Orthonormal ℝ (fun i => (b i : E)))
    (rank : (⊥ : Submodule ℝ E) < ⊤) (F : Flag (Fin p) (finrank ℝ E)) (k : ℕ)
include h rank

/-- Primal endpoint at any prefix of this flag. -/
theorem primal_hit (pos : 0 ≤ θ) (lt : θ < Real.logb 2 p)
    (small : 2 ≤ finrank ℝ E → (finrank ℝ E : ℝ) * θ < 1 / 2) :
    outgoing (preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun F k)) ⊥ ≤ θ ↔
      Hit (coordinates (Fin p) (finrank ℝ E)) (F.val k) := by
  rw [endpoint b h rank _ pos lt small,coordinate_iff]
  exact exists_congr fun i => by rw [residual_mem,code_axis]

/-- Dual endpoint at the same prefix, using the actual annihilator
of the reduced primal lattice. -/
theorem dual_hit (pos : 0 ≤ θ) (lt : θ < Real.logb 2 p)
    (small : 2 ≤ finrank ℝ E → (finrank ℝ E : ℝ) * θ < 1 / 2) :
    outgoing (preimageGrade (Persistence.annihilator
      (residualSpace (b.baseChange (ZMod p)).equivFun F k))) ⊥ ≤ θ ↔
      Hit (coordinates (Fin p) (finrank ℝ E)) (AdaptiveFlags.annihilator (F.val k)) := by
  obtain ⟨c,paired,same⟩ := Cubic.dual_basis h
  have hc : Orthonormal ℝ (fun i => (c i : E)) := by rwa [funext same]
  rw [endpoint c hc rank _ pos lt small,coordinate_iff]
  exact exists_congr (dual_axis b c paired F k)

theorem primal_zero :
    outgoing (preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun F k)) ⊥ ≤ 0 ↔
      Hit (coordinates (Fin p) (finrank ℝ E)) (F.val k) :=
  primal_hit b h rank F k le_rfl
    (Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (by simp)

theorem dual_zero :
    outgoing (preimageGrade (Persistence.annihilator
      (residualSpace (b.baseChange (ZMod p)).equivFun F k))) ⊥ ≤ 0 ↔
      Hit (coordinates (Fin p) (finrank ℝ E)) (AdaptiveFlags.annihilator (F.val k)) :=
  dual_hit b h rank F k le_rfl
    (Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (by simp)

end Persistence.Cubic
