import Persistence.SimplexFree
import Persistence.TailInputs

/-! CCXXX §7. A competing failure forces five spare coordinates. Near
the end of the right flag every cubic failure is already an axis hit.
At the other end the full simplex section alone forces failure. -/
noncomputable section
namespace Persistence.Payment
open Module Submodule Adaptation FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple)
open scoped TensorProduct
variable {k p m h : ℕ} [Fact p.Prime] {w : List ℕ}

def needed (k p t : ℕ) := ⌈(t:ℝ) * Real.logb 2 p / circuitConstant k⌉₊

theorem cube_witness {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊)
    (H : (ZMod p ⊗[ℤ] Deformation.lattice k 0) →ₗ[ZMod p] V)
    (miss : ∀ i, H (reduce p (Deformation.basis hk (le_refl (0:ℝ)) i)) ≠ 0)
    (hit : outgoing (preimageGrade H.ker) ⊥ ≤ circuitConstant k) :
    ∃ (I : Set (Fin k)) (Y : Submodule (ZMod p) V),
      1 ≤ finrank (ZMod p) Y ∧ finrank (ZMod p) Y ≤ m ∧
      (∀ i ∈ I, H (reduce p (Deformation.basis hk (le_refl (0:ℝ)) i)) ∈ Y) ∧
      needed k p (finrank (ZMod p) Y) ≤ I.ncard := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let b := Deformation.basis hk (le_refl (0:ℝ))
  have ho : Orthonormal ℝ (fun i => (b i : Deformation.Ambient k)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp [b,Deformation.basis_apply,Deformation.dot le_rfl,Deformation.scale]
  obtain ⟨I,Y,_,pos,inc,pay⟩ := concentration hk b ho H miss hit
  have pc := (cut_ranks hk hm eq).2.2
  have pl : 0 < Real.logb 2 p := Real.logb_pos (by norm_num)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have size : (I.ncard:ℝ) ≤ k := by
    exact_mod_cast (show I.ncard ≤ k by simpa using Set.ncard_le_ncard (Set.subset_univ I))
  refine ⟨I,Y,pos,?_,inc,Nat.ceil_le.mpr ((div_le_iff₀ pc).mpr pay)⟩
  rw [eq]
  exact Nat.le_floor ((le_div_iff₀ pl).mpr (pay.trans (mul_le_mul_of_nonneg_right size pc.le)))

variable [NeZero k]

private theorem rank : (⊥ : Submodule ℝ (Simplex.space k)) < ⊤ :=
  (bot_lt_iff_ne_bot.mpr (mt span_singleton_eq_bot.mp
    (Simplex.nonzero (Fin.last k)))).trans_le le_top

theorem early (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊)
    (le : h ≤ k) (low : h ≤ m) (word : w.reverse = Pair.deletion k h)
    (L : ChainTuple p ![1,k]) : ¬ simplex k p w L := by
  rw [simplex,Pair.at_left _ _ rank L word,sub_sub_cancel,not_lt]
  let b := vertexBasis k
  let W := residualSpace (b.baseChange (ZMod p)).equivFun (observe (prime p) (L 1)) h
  have d := preimage_between (Fact.out : p.Prime) W
  have := discrete_sub d.upper
  have := d.lattice
  obtain ⟨_,_,_,_,mn⟩ := outgoing_attained (M:=preimageGrade W) (rank (k:=k))
  refine (mn ⊤ full_top rank).trans ?_
  have dimtop : dim (⊤ : Submodule ℝ (Simplex.space k)) = k := by
    rw [dim,finrank_top,finrank_eq_card_basis (b.ofZLatticeBasis ℝ _),Fintype.card_fin]
  have pay := image_cost W.mkQ (full_top (M:=Simplex.lattice k))
  rw [ker_mkQ,(Simplex.normalized k).unit,zero_add] at pay
  have cap := (image W.mkQ ⊤).finrank_le
  have dims := W.finrank_quotient_add_finrank
  have rw : finrank (ZMod p) W = k - h := residual_rank _ _ le
  rw [rw,Module.finrank_baseChange,finrank_eq_card_basis b,Fintype.card_fin] at dims
  have lim : finrank (ZMod p) (image W.mkQ ⊤) ≤ m := by omega
  have pl : 0 < Real.logb 2 p := Real.logb_pos (by norm_num)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lim' := (Nat.le_floor_iff' (by omega : m ≠ 0)).mp eq.le
  rw [slope,cost_bot,show dim (⊥ : Submodule ℝ (Simplex.space k)) = 0 by simp [dim],
    sub_zero,sub_zero,dimtop,pay,div_le_iff₀ (by positivity),mul_comm (circuitConstant k)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lim) pl.le).trans ((le_div_iff₀ pl).mp lim')

theorem late (hk : 1 < k) (hm : 1 ≤ m)
    (eq : m = ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊)
    (le : h ≤ k) (short : k < h+5) (word : w.reverse = Pair.deletion k h)
    (L : ChainTuple p ![1,k]) (pass : simplex k p w L) : cube hk p w L := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let b := Deformation.basis hk (le_refl (0:ℝ))
  let F : AdaptiveFlags.Flag (Fin p) k := observe (prime p) (L 1)
  let W := residualSpace (b.baseChange (ZMod p)).equivFun F h
  have rk : (⊥ : Submodule ℝ (Deformation.Ambient k)) < ⊤ :=
    (Deformation.plane_cheap hk).1.trans_le le_top
  rw [simplex,Pair.at_left _ _ rank L word,sub_sub_cancel] at pass
  rw [cube,Pair.at_left _ _ rk L word,sub_sub_cancel]
  by_contra! hit
  have miss (i : Fin k) : W.mkQ (reduce p (b i)) ≠ 0 := by
    rw [ne_eq,← LinearMap.mem_ker,ker_mkQ]
    unfold W
    rw [residual_mem,Cubic.code_axis]
    exact fun a => pass.not_ge (simplex_failure F h (Or.inl ⟨i,a⟩))
  obtain ⟨I,Y,pos,bound,inc,pay⟩ := cube_witness hk hm eq W.mkQ miss (by rwa [ker_mkQ])
  have cap := column_cap b W I Y inc
  have dimw : finrank (ZMod p) W = k - h := residual_rank _ _ le
  have strict : 5 * finrank (ZMod p) Y < needed k p (finrank (ZMod p) Y) :=
    ((tail_inputs hk hm eq).2.2.2.1 _ pos bound).1
  omega

end Persistence.Payment
