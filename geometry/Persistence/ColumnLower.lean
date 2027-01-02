import Persistence.ColumnCount

/-! A lower bound from full-rank nonzero-column matrices of sum zero. -/
noncomputable section
namespace Persistence.Payment.Columns
open Module Submodule Finset
variable {k h p : ℕ} [Fact p.Prime]

def spans (v : Fin k → Point p h) :=
  span (ZMod p) (Set.range (unpack v)) = ⊤

def total (v : Fin k → Point p h) := ∑ i, unpack v i

theorem bad_rank (slack : h+4 ≤ k) :
    ({v : Fin k → Point p h | ¬ spans v}.ncard : ℝ) ≤ ((p:ℝ)^h-1)^k / 16 := by
  classical
  let L := (Fin h → ZMod p) →ₗ[ZMod p] ZMod p
  let B := {f : L // f ≠ 0}
  let : Fintype L := Fintype.ofInjective (fun f : L => (f : (Fin h → ZMod p) → ZMod p))
    DFunLike.coe_injective
  let Q := fun f : B => fun v : Fin k → Point p h => ∀ i, unpack v i ∈ f.val.ker
  have cover : ∀ v, ¬ spans v → ∃ f, Q f v := by
    intro v hv
    obtain ⟨f,hf,le⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hv)
    exact ⟨⟨f,hf⟩,fun i => le (subset_span (Set.mem_range_self i))⟩
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have pp : (0:ℝ) < p := by linarith
  have bound (f : B) : ({v | Q f v}.ncard : ℝ) ≤ (((p:ℝ)^h-1)/p)^k := by
    have r := finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp f.property))
    rw [finrank_top,finrank_pi,Fintype.card_fin] at r
    unfold Q
    rw [card_all]
    apply pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    rw [le_div_iff₀ pp,sub_mul,one_mul,← pow_succ]
    have e : (p:ℝ)^(finrank (ZMod p) f.val.ker + 1) ≤ (p:ℝ)^h :=
      pow_le_pow_right₀ (by linarith) r
    linarith
  have bc : (Fintype.card B : ℝ) = (p:ℝ)^h - 1 := by
    unfold B L
    rw [card_nonzero (p := p),finrank_linearMap (ZMod p),finrank_pi,Fintype.card_fin,
      Module.finrank_self,mul_one]
  have e : 16 * ((p:ℝ)^h-1) ≤ (p:ℝ)^k := calc
    _ ≤ (2:ℝ)^4 * (p:ℝ)^h := by linarith
    _ ≤ (p:ℝ)^4 * (p:ℝ)^h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp 4) (by positivity)
    _ ≤ _ := by
      rw [mul_comm,← pow_add]
      exact pow_le_pow_right₀ (by linarith) slack
  apply (union_bound _ Q cover).trans
  refine (sum_le_sum (fun f _ => bound f)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,bc,div_pow,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have nonneg : 0 ≤ (p:ℝ)^h-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_right e (pow_nonneg nonneg k)]

theorem zero_total :
    ({v : Fin (k+1) → Point p h | total v = 0}.ncard : ℝ) ≤ ((p:ℝ)^h-1)^k := by
  classical
  let tail := fun (v : Fin (k+1) → Point p h) (i : Fin k) => v i.succ
  have inj : Set.InjOn tail {v | total v = 0} := by
    intro v hv w hw he
    have step (i : Fin k) : v i.succ = w i.succ := congrFun he i
    change total v = 0 at hv
    change total w = 0 at hw
    have e := hv.trans hw.symm
    simp only [total,Fin.sum_univ_succ,unpack,step,add_left_inj] at e
    funext j
    exact Fin.cases (Subtype.ext e) step j
  have c := Set.ncard_le_ncard_of_injOn tail (t := Set.univ) (fun _ _ => trivial) inj
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_pi_const] at c
  simpa only [Nat.cast_pow,card_point] using (Nat.cast_le (α := ℝ)).mpr c

theorem completion :
    {v : Fin k → Point p h | spans v ∧ total v ≠ 0}.ncard ≤
      {v : Fin (k+1) → Point p h | spans v ∧ total v = 0}.ncard := by
  classical
  let G := {v : Fin k → Point p h | spans v ∧ total v ≠ 0}
  let f : G → Fin (k+1) → Point p h := fun v =>
    Fin.cons ⟨-total v.val,neg_ne_zero.mpr v.property.2⟩ v.val
  have step (v : G) (i : Fin k) : f v i.succ = v.val i := by simp [f]
  have maps (v : G) : spans (f v) ∧ total (f v) = 0 := by
    refine ⟨?_,?_⟩
    · have eq : span (ZMod p) (Set.range (unpack v.val)) = ⊤ := v.property.1
      unfold spans
      refine top_unique (eq.ge.trans (span_mono ?_))
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,by rw [unpack,step]; rfl⟩
    simp [total,Fin.sum_univ_succ,unpack,f]
  have inj : Function.Injective f := by
    intro v w eq
    exact Subtype.ext (funext fun i => (step v i).symm.trans
      ((congrFun eq i.succ).trans (step w i)))
  have e := Set.ncard_le_ncard_of_injOn f (s := Set.univ)
    (t := {v | spans v ∧ total v = 0}) (fun v _ => maps v) inj.injOn
  rw [Set.ncard_univ,Nat.card_coe_set_eq] at e
  exact e

theorem lower (hh : 2 ≤ h) (slack : h+5 ≤ k) :
    4/5 * ((p:ℝ)^h-1)^k ≤
      (p:ℝ)^h * {v : Fin k → Point p h | spans v ∧ total v = 0}.ncard := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  let G := {v : Fin (n+1) → Point p h | spans v ∧ total v ≠ 0}
  let B := {v : Fin (n+1) → Point p h | ¬ spans v}
  let C := {v : Fin (n+1) → Point p h | total v = 0}
  have cover : Set.univ ⊆ G ∪ (B ∪ C) := by
    intro v _
    by_cases h : spans v
    · by_cases s : total v = 0
      · exact Or.inr (Or.inr s)
      exact Or.inl ⟨h,s⟩
    exact Or.inr (Or.inl h)
  have e := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (completion (p := p) (h := h) (k := n+1)) (Set.ncard_union_le B C)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_pi_const] at e
  have ce := (Nat.cast_le (α := ℝ)).mpr e
  rw [Nat.cast_pow,card_point,Nat.cast_add,Nat.cast_add] at ce
  have low := ce.trans (add_le_add le_rfl (add_le_add
    (bad_rank (p := p) (k := n+1) (by omega)) zero_total))
  have N := four (p := p) hh
  have u : 0 ≤ ((p:ℝ)^h-1)^n := pow_nonneg (by linarith) _
  have aux : 0 ≤ 11*((p:ℝ)^h)^2-27*(p:ℝ)^h-64 := by nlinarith
  rw [pow_succ] at low
  rw [pow_succ,pow_succ]
  linarith only [mul_nonneg aux u,mul_le_mul_of_nonneg_left low (show 0 ≤ (p:ℝ)^h by positivity)]

end Persistence.Payment.Columns
