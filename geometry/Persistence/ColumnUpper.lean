import Persistence.ColumnCount

/-! A weighted count of tuples with many columns in one small space. -/
noncomputable section
namespace Persistence.Payment.Columns
open Module Submodule Finset
variable {k h p m t : ℕ} [Fact p.Prime]

def crowd (r : ℕ) (Y : Submodule (ZMod p) (Fin h → ZMod p)) (v : Fin k → Point p h) :=
  r ≤ {i | unpack v i ∈ Y}.ncard

theorem weighted (Y : Submodule (ZMod p) (Fin h → ZMod p)) (r : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    ({v : Fin k → Point p h | crowd r Y v}.ncard : ℝ) * (1+b)^r ≤
      ((p:ℝ)^h-1 + ((p:ℝ)^(finrank (ZMod p) Y)-1)*b)^k := by
  classical
  let W := fun x : Point p h => if x.val ∈ Y then 1+b else (1:ℝ)
  have sw : (∑ x, W x) = (p:ℝ)^h-1 + ((p:ℝ)^(finrank (ZMod p) Y)-1)*b := by
    have e (x : Point p h) : W x = 1 + (if x.val ∈ Y then 1 else 0)*b := by
      unfold W
      split <;> ring
    simp_rw [e]
    rw [sum_add_distrib,← sum_mul,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,
      card_point,← card_filter,card_point_in]
  have prod (v : Fin k → Point p h) :
      ∏ i, W (v i) = (1+b)^{i | unpack v i ∈ Y}.ncard := by
    unfold W
    rw [prod_ite,prod_const,prod_const_one,mul_one,card_filter]
    rfl
  have full := Fintype.prod_sum (κ := fun _ : Fin k => Point p h) (fun _ x => W x)
  rw [prod_const,card_univ,Fintype.card_fin,sw] at full
  rw [card_filter,← sum_boole,sum_mul,full]
  refine sum_le_sum fun v _ => ?_
  rw [prod]
  split_ifs with hv
  · rw [one_mul]
    exact pow_le_pow_right₀ (by linarith) hv
  rw [zero_mul]
  positivity

theorem fixed_space (hh : 2 ≤ h) (Y : Submodule (ZMod p) (Fin h → ZMod p))
    (dim : finrank (ZMod p) Y = t) (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ({v : Fin k → Point p h | crowd r Y v}.ncard : ℝ) ≤
      ((p:ℝ)^h-1)^k * (1 + (((p:ℝ)^t-1)/((p:ℝ)^h-1)) * b)^k / (1+b)^r := by
  have pos : 0 < (p:ℝ)^h-1 := by linarith [four (p := p) hh]
  rw [le_div_iff₀ (by positivity),← mul_pow]
  have step := weighted (k := k) Y r hb
  rw [dim] at step
  convert step using 2
  field_simp

theorem generators (Y : Submodule (ZMod p) (Fin h → ZMod p))
    (dim : finrank (ZMod p) Y = t) :
    ∃ v : Fin t → Point p h, span (ZMod p) (Set.range (unpack v)) = Y := by
  let B := finBasisOfFinrankEq (ZMod p) Y dim
  let v : Fin t → Point p h := fun i =>
    ⟨B i,fun e => B.ne_zero i (Subtype.ext e)⟩
  refine ⟨v,?_⟩
  have eq : Set.range (unpack v) = Y.subtype '' Set.range B :=
    (Set.range_comp Y.subtype B)
  rw [eq,← map_span,B.span_eq,Submodule.map_top,range_subtype]

def some_space (t r : ℕ) (v : Fin k → Point p h) :=
  ∃ Y : Submodule (ZMod p) (Fin h → ZMod p), finrank (ZMod p) Y = t ∧ crowd r Y v

theorem fixed_rank (hh : 2 ≤ h) (t r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ({v : Fin k → Point p h | some_space t r v}.ncard : ℝ) ≤
      ((p:ℝ)^h-1)^t * (((p:ℝ)^h-1)^k * (1 + (((p:ℝ)^t-1)/((p:ℝ)^h-1)) * b)^k /
      (1+b)^r) := by
  classical
  let X := fun g : Fin t → Point p h => span (ZMod p) (Set.range (unpack g))
  let Q := fun g => fun v : Fin k → Point p h =>
    finrank (ZMod p) (X g) = t ∧ crowd r (X g) v
  have cover : ∀ v, some_space t r v → ∃ g, Q g v := by
    rintro v ⟨Y,dim,mem⟩
    obtain ⟨g,eq⟩ := generators Y dim
    exact ⟨g,by unfold Q X; rw [eq]; exact ⟨dim,mem⟩⟩
  apply (union_bound _ Q cover).trans
  rw [← card_point,← Nat.cast_pow,← Fintype.card_pi_const,← nsmul_eq_mul,
    ← card_univ,← sum_const]
  refine sum_le_sum fun g _ => ?_
  rw [card_point]
  by_cases eq : finrank (ZMod p) (X g) = t
  · have le := Set.ncard_le_ncard (s := {v | Q g v})
      (t := {v | crowd r (X g) v}) (fun _ hv => hv.2)
    exact ((Nat.cast_le (α := ℝ)).mpr le).trans (fixed_space hh _ eq r hb)
  have no : {v | Q g v} = ∅ := by ext v; simp [Q,eq]
  rw [no,Set.ncard_empty,Nat.cast_zero]
  have pos : 0 < (p:ℝ)^h-1 := by linarith [four (p := p) hh]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have pt := sub_nonneg.mpr (one_le_pow₀ (n := t) pp)
  positivity

theorem upper (hh : 2 ≤ h) (R : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (p:ℝ)^h * {v : Fin k → Point p h | Compete m R (unpack v)}.ncard ≤
      (∑ t ∈ Icc 1 m, (p:ℝ)^h * (((p:ℝ)^h-1)^t) *
        (1 + (((p:ℝ)^t-1)/((p:ℝ)^h-1)) * b)^k / (1 + b)^(R t)) * ((p:ℝ)^h-1)^k := by
  classical
  let Q := fun t : Icc 1 m => fun v : Fin k → Point p h => some_space t (R t) v
  have cover : ∀ v, Compete m R (unpack v) → ∃ t, Q t v := by
    rintro v (⟨i,hv⟩ | ⟨Y,lo,hi,mem⟩)
    · exact False.elim ((v i).property hv)
    exact ⟨⟨finrank (ZMod p) Y,mem_Icc.mpr ⟨lo,hi⟩⟩,Y,rfl,mem⟩
  apply (mul_le_mul_of_nonneg_left (union_bound _ Q cover) (by positivity : 0 ≤ (p:ℝ)^h)).trans
  rw [mul_sum,sum_mul,← sum_attach (Icc 1 m)]
  change (∑ t : Icc 1 m, _) ≤ (∑ t : Icc 1 m, _)
  refine sum_le_sum fun t _ => ?_
  apply (mul_le_mul_of_nonneg_left (fixed_rank (k := k) hh t.val (R t) hb)
    (by positivity : 0 ≤ (p:ℝ)^h)).trans
  exact le_of_eq (by ring)

end Persistence.Payment.Columns
