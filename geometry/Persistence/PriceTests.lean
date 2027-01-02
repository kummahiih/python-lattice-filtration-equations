import Persistence.PriceInput
import Persistence.AmbientMinimum

/-! CCXXX §10. The rational comparisons are equivalent to the real
conditions on actual squared covolumes. This includes both tie cases. -/
namespace Persistence.Profile
open Module FiniteIncidence Adaptation

section Arithmetic

variable {p e m r s : ℕ} {Q : ℚ} {g : ℝ}

private theorem smallPrice_iff (hp : 0 < p) (he : 0 < e) (hm : 0 < m)
    (pos : 0 < (Q : ℝ)) (eq : Real.logb 2 (Q : ℝ) = e * g) :
    smallPrice p e m Q ↔
      (2 ≤ m → (5 * (m : ℝ) - 4) * (Real.logb 2 p - g) < 6 * cTwo) := by
  by_cases h : m = 1
  · simp [smallPrice,h]
  have two : 2 ≤ m := by omega
  have ep : 0 < (e : ℝ) := by exact_mod_cast he
  rw [smallPrice,or_iff_right h,imp_iff_right two]
  rw [← Rat.cast_lt (K:=ℝ)]
  push_cast
  rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_div (by positivity) pos.ne',eq,Real.logb_pow,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 4 ≤ 5*m by omega),Nat.cast_mul,cTwo]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro t
  · apply lt_of_mul_lt_mul_left _ ep.le
    linarith only [t]
  linarith only [mul_lt_mul_of_pos_left t ep]

private theorem meanOrder_iff (hp : 1 < p) (hr : 0 < r) (hs : 0 < s) (a b : ℕ)
    (hg : 0 < g) (pos : 0 < (Q : ℝ))
    (eq : Real.logb 2 (Q : ℝ) = 2 * r * s * g) :
    meanOrder p r s a b Q ↔
      (a : ℝ) / r * Real.logb 2 p - b / (s : ℝ) * Real.logb 2 p < g := by
  have ep : 0 < (2:ℝ)*r*s := by positivity
  have expand : (2:ℝ)*r*s * (a / (r:ℝ) * Real.logb 2 p - b / (s:ℝ) * Real.logb 2 p) =
      2 * ((a:ℝ)*s - b*r) * Real.logb 2 p := by
    field_simp
  rw [← mul_lt_mul_iff_right₀ ep,expand,meanOrder]
  by_cases le : a*s ≤ b*r
  · refine iff_of_true (.inl le) ?_
    have low : (a:ℝ)*s - b*r ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le)
    have log := Real.logb_pos (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hp : (1:ℝ) < p)
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) low) log.le) (mul_pos ep hg)
  rw [or_iff_right le,← Rat.cast_lt (K:=ℝ)]
  push_cast
  rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (by positivity) pos,
    Real.logb_pow,eq,Nat.cast_mul,Nat.cast_sub (le_of_not_ge le)]
  push_cast
  rfl

end Arithmetic

variable {d : ℕ} {A : Fin d → ℚ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    (z : Profile M d) (h : z.Exact) (data : z.BoundInput A) (p : ℕ) [Fact p.Prime]

include h data

theorem exposed_iff (i j : Fin d) (adj : j.val = i.val + 1) :
    exposed z.width A p i ↔ vulnerable p z.gap i := by
  have he : 0 < (cutPower z.width i j : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (z.width_pos i)) (z.width_pos j))
  obtain ⟨pos,eq⟩ := z.ratio_log h data i j adj
  have hp := (Fact.out : p.Prime).pos
  have test : cutRatio z.width A i j ≤ (p:ℚ) ^ cutPower z.width i j ↔ vulnerable p z.gap i := by
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_pow,Rat.cast_natCast,
      ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) pos (by positivity),eq,
      Real.logb_pow,mul_le_mul_iff_right₀ he]
    rfl
  refine ⟨?_,fun a => ⟨j,adj,test.mpr a⟩⟩
  rintro ⟨k,ak,q⟩
  exact test.mp ((show k = j from Fin.ext (ak.trans adj.symm)) ▸ q)

theorem certified_iff (i j : Fin d) (adj : j.val = i.val + 1) :
    certified z.width A p i ↔
      Allowance (max (z.width i) (z.width j)) (Real.logb 2 p - z.gap i) := by
  have he : 0 < cutPower z.width i j :=
    Nat.mul_pos (Nat.mul_pos (by decide) (z.width_pos i)) (z.width_pos j)
  have hm := (z.width_pos i).trans_le (le_max_left _ (z.width j))
  obtain ⟨pos,eq⟩ := z.ratio_log h data i j adj
  have test := smallPrice_iff (Fact.out : p.Prime).pos he hm pos eq
  rw [certified,z.exposed_iff h data p i j adj,vulnerable,Allowance,sub_nonneg]
  refine and_congr_right (fun _ => ⟨?_,fun a => ⟨j,adj,test.mpr a⟩⟩)
  rintro ⟨k,ak,q⟩
  exact test.mp ((show k = j from Fin.ext (ak.trans adj.symm)) ▸ q)

theorem qualifies_certified : Qualifies p z.width (certified z.width A p) z.gap := by
  intro i j c adj
  refine ⟨?_,(z.certified_iff h data p i j adj).mp c⟩
  rw [z.gap_at i j adj]
  exact sub_pos.mpr (z.increasing h (show i < j from Fin.lt_def.mpr (by omega)))

/-- The arithmetic test works at arbitrary nonnegative counts, even
before restricting to those visited by a particular schedule. -/
theorem meanOrder_at (i j : Fin d) (adj : j.val = i.val + 1) (a b : ℕ) :
    meanOrder p (z.width i) (z.width j) a b (cutRatio z.width A i j) ↔
      z.meanAt p i a < z.meanAt p j b := by
  obtain ⟨pos,eq⟩ := z.ratio_log h data i j adj
  rw [cutPower,z.gap_at i j adj] at eq
  push_cast at eq
  have hg := sub_pos.mpr (z.increasing h (show i < j from Fin.lt_def.mpr (by omega)))
  rw [meanOrder_iff (Fact.out : p.Prime).one_lt (z.width_pos i) (z.width_pos j) a b hg pos eq,
    meanAt,meanAt]
  constructor <;> intro t <;> linarith

theorem upperTest_eq : upperTest z.width A p = z.meanPass p := by
  funext w
  apply propext
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun i =>
    forall_congr' fun j => forall_congr' fun adj => z.meanOrder_at h data p i j adj _ _

/-- The arithmetic selector uses exactly the whole vulnerable set
when the real cutoff hypothesis holds at every vulnerable cut. -/
theorem cutoff_iff : Cutoff p z.width z.gap ↔
    ∀ i, exposed z.width A p i → certified z.width A p i := by
  constructor
  · intro cut i v
    obtain ⟨j,adj,_⟩ := id v
    exact (z.certified_iff h data p i j adj).mpr
      (z.qualifies h cut i j ((z.exposed_iff h data p i j adj).mp v) adj).2
  intro all i j v adj big
  have sel := all i ((z.exposed_iff h data p i j adj).mpr v)
  have allow := ((z.certified_iff h data p i j adj).mp sel).2 big
  have two : (2 : ℝ) ≤ (max (z.width i) (z.width j) : ℕ) := by exact_mod_cast big
  rw [Nat.cast_max] at two allow
  exact (lt_div_iff₀ (by linarith)).mpr (by rwa [mul_comm])

/-- The cubic competitor realizes exactly the same rational input. -/
theorem reference_input : (z.reference h).BoundInput A := by
  intro i
  rw [data i]
  have x := z.grade_face h i
  have y := (z.reference h).grade_face (z.reference_exact h) i
  apply (Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 2)).injOn
    (Set.mem_Ioi.mpr x.positive) (Set.mem_Ioi.mpr y.positive)
  rw [x.log_squared,y.log_squared,z.reference_mean h]
  rfl

end Persistence.Profile
