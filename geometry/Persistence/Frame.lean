import Persistence.Angles
import Mathlib.Analysis.Matrix.PosDef

/-!
Sharp Euclidean frame bound for dependent directions (CCXXX §§3 and 5).
The linear coefficient of the Gram characteristic polynomial counts
the principal minors and removes a single zero eigenvalue.
-/
noncomputable section
namespace Persistence.Adaptation
open Matrix Finset Polynomial
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gram3 (x y z : E) : ℝ := (Matrix.gram ℝ ![x,y,z]).det

/-- The sum of squared volumes of all deletions, with no assumption that
the original dependence was minimal. -/
theorem frame_dependent {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : 0 < d) (size : Fintype.card ι = d + 1)
    (v : ι → E) (dep : ¬ LinearIndependent ℝ v) :
    (∑ s ∈ univ.powersetCard d, (gram ℝ (fun i : s => v i.val)).det)
      ≤ ((∑ i, ‖v i‖ ^ 2) / d) ^ d := by
  let G := gram ℝ v
  have psd := posSemidef_gram ℝ v
  let lam := psd.isHermitian.eigenvalues
  have pos : ∀ i, 0 ≤ lam i := psd.eigenvalues_nonneg
  have z : G.det = 0 := by
    by_contra h
    exact dep (linearIndependent_of_det_gram_ne_zero h)
  rw [psd.isHermitian.det_eq_prod_eigenvalues] at z
  simp only [RCLike.ofReal_real_eq_id,id_eq] at z
  obtain ⟨i,hi,zi⟩ := Finset.prod_eq_zero_iff.mp z
  change lam i = 0 at zi
  let J := (univ : Finset ι).erase i
  have card : J.card = d := by rw [card_erase_of_mem hi,card_univ,size,Nat.add_sub_cancel]
  have tr : ∑ j ∈ J, lam j = ∑ j, ‖v j‖ ^ 2 := by
    have e : G.trace = ∑ j, lam j := psd.isHermitian.trace_eq_sum_eigenvalues
    rw [← sum_erase_add _ _ hi, zi, add_zero] at e
    rw [← e]
    simp [G,Matrix.trace]
  have poly : G.charpoly.coeff 1 = (-1)^d * ∏ j ∈ J, lam j := by
    have e : G.charpoly = ∏ j, (X - C (lam j)) := psd.isHermitian.charpoly_eq
    rw [e, ← prod_erase_mul _ _ hi, zi, map_zero, sub_zero, coeff_mul_X _ 0,
        coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [eval_sub,eval_X,eval_C,zero_sub, Finset.prod_neg]
    rw [show (univ.erase i).card = d from card]
  have minors := G.charpoly_coeff_eq_sum_minors d (by omega)
  rw [size,Nat.add_sub_cancel_left,poly] at minors
  have eq := mul_left_cancel₀ (by simp : (-1 : ℝ)^d ≠ 0) minors
  change (∑ s ∈ univ.powersetCard d, (G.submatrix (Subtype.val : s → ι) Subtype.val).det)
    ≤ _
  rw [← eq, ← tr]
  have am := Real.geom_mean_le_arith_mean J (fun _ => 1) lam
    (by simp) (by simp [card,hd]) (fun i _ => pos i)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, card, one_mul] at am
  have ge : 0 ≤ ∏ i ∈ J, lam i := Finset.prod_nonneg (fun i _ => pos i)
  have bd := pow_le_pow_left₀ (Real.rpow_nonneg ge _) am d
  rwa [Real.rpow_inv_natCast_pow ge hd.ne'] at bd

private theorem minor_three (v : Fin 4 → E) (s : Finset (Fin 4))
    (f : Fin 3 → Fin 4) (mem : ∀ i, f i ∈ s)
    (inj : ∀ i j, f i = f j → i = j) (card : s.card = 3) :
    (gram ℝ (fun i : s => v i.val)).det = gram3 (v (f 0)) (v (f 1)) (v (f 2)) := by
  let g : Fin 3 → s := fun i => ⟨f i,mem i⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun i j h => inj i j (congrArg Subtype.val h),by simp [card]⟩)
  rw [← det_submatrix_equiv_self e]
  change (gram ℝ (v ∘ f)).det = _
  rw [show v ∘ f = ![v (f 0),v (f 1),v (f 2)] by funext i; fin_cases i <;> rfl]
  rfl

private theorem minors_four (x y z w : E) :
    (∑ s ∈ (univ : Finset (Fin 4)).powersetCard 3,
      (gram ℝ (fun i : s => ![x,y,z,w] i.val)).det) =
    gram3 x y z + gram3 y z w + gram3 z w x + gram3 w x y := by
  have hs : (univ : Finset (Fin 4)).powersetCard 3 =
      {{0,1,2},{1,2,3},{2,3,0},{3,0,1}} := by decide
  rw [hs, sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  let v := ![x,y,z,w]
  rw [minor_three v {0,1,2} ![0,1,2] (by decide) (by decide) (by decide),
      minor_three v {1,2,3} ![1,2,3] (by decide) (by decide) (by decide),
      minor_three v {2,3,0} ![2,3,0] (by decide) (by decide) (by decide),
      minor_three v {3,0,1} ![3,0,1] (by decide) (by decide) (by decide)]
  simp [v,add_assoc]

private def unitVec (x : E) : E := ‖x‖⁻¹ • x

private theorem gram3_unit (x y z : E) :
    gram3 (unitVec x) (unitVec y) (unitVec z) =
    gram3 x y z / (‖x‖^2 * ‖y‖^2 * ‖z‖^2) := by
  simp [gram3,unitVec,det_fin_three,real_inner_smul_left,real_inner_smul_right,norm_smul]
  ring

/-- Four direction vectors satisfying one relation. Each summand is
the squared volume on three unit directions. -/
theorem frame_four {x y z w : E} (rel : x + y + z + w = 0)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nw : w ≠ 0) :
    (gram3 x y z / (‖x‖^2 * ‖y‖^2 * ‖z‖^2)) +
    (gram3 y z w / (‖y‖^2 * ‖z‖^2 * ‖w‖^2)) +
    (gram3 z w x / (‖z‖^2 * ‖w‖^2 * ‖x‖^2)) +
    (gram3 w x y / (‖w‖^2 * ‖x‖^2 * ‖y‖^2)) ≤ 64/27 := by
  let v := ![unitVec x,unitVec y,unitVec z,unitVec w]
  have dep : ¬ LinearIndependent ℝ v := by
    intro hi
    have e : ∑ i, ![‖x‖,‖y‖,‖z‖,‖w‖] i • v i = 0 := by
      simp [v,unitVec,Fin.sum_univ_succ,smul_inv_smul₀,
        norm_ne_zero_iff.mpr nx,norm_ne_zero_iff.mpr ny,norm_ne_zero_iff.mpr nz,
        norm_ne_zero_iff.mpr nw,← add_assoc,rel]
    exact (norm_ne_zero_iff.mpr nx) (Fintype.linearIndependent_iff.mp hi _ e 0)
  have bd := frame_dependent (d := 3) (by decide) (by decide) v dep
  have unit : ∀ {a : E}, a ≠ 0 → ‖unitVec a‖ = 1 :=
    fun {_} h => norm_smul_inv_norm (𝕜 := ℝ) h
  unfold v at bd
  rw [minors_four,gram3_unit,gram3_unit,gram3_unit,gram3_unit] at bd
  refine bd.trans ?_
  norm_num [Fin.sum_univ_succ,unit nx,unit ny,unit nz,unit nw]

end Persistence.Adaptation
