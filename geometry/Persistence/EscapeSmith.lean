import Persistence.EscapeIndex
import Persistence.SmithBounds

/-! CCXXIX §4. Evaluate the distance on an actual Smith placement.
Commensurability forces the scalar of the first factor to be rational.
Only successive *ratios* of factors need be integral. -/
noncomputable section
namespace Persistence.Escape
open Module Submodule Smith
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {d m n : ℕ} {t : Fin (d+1) → ℝ}

private theorem rescale (b : Basis (Fin (d+1)) ℝ E) (t : Fin (d+1) → ℝ) (q : ℝ) :
    dilate q (lattice b t) = lattice b (fun i => q * t i) := by
  rw [dilate,lattice,Submodule.map_span,← Set.range_comp]
  simp [lattice,Function.comp_def,mul_smul]

theorem coordinate {ι : Type} (b : Basis ι ℝ E) (i : ι) {a : ℝ}
    (pos : 0 < a) (mem : a • b i ∈ span ℤ (Set.range b)) :
    ∃ k : ℕ, a = k := by
  obtain ⟨z,hz⟩ := (b.mem_span_iff_repr_mem ℤ _).mp mem i
  simp [map_smul] at hz
  have p : 0 < z := by exact_mod_cast hz.symm ▸ pos
  exact ⟨z.toNat,hz.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg p.le).symm)⟩

private theorem left_integer (b : Basis (Fin (d+1)) ℝ E) (h : Factors t)
    {q : ℝ} (pos : 0 < q)
    (inc : dilate q (lattice b t) ≤ span ℤ (Set.range b)) :
    ∃ k : ℕ, q * t 0 = k := by
  rw [rescale] at inc
  exact coordinate b 0 (mul_pos pos (h.pos _)) (inc (subset_span (Set.mem_range_self 0)))

private theorem right_integer (b : Basis (Fin (d+1)) ℝ E) (h : Factors t)
    {q : ℝ} (pos : 0 < q)
    (inc : Between (span ℤ (Set.range b)) (dilate q (lattice b t)) m) :
    ∃ k : ℕ, (m:ℝ) = k * (q * t (Fin.last d)) := by
  let i := Fin.last d
  let u := fun j => q * t j
  have p (j) : 0 < u j := mul_pos pos (h.pos _)
  let c := b.unitsSMul (fun j => Units.mk0 (u j) (p j).ne')
  have eq (j) : c j = u j • b j :=
    (Basis.unitsSMul_apply (v:=b) (w:=fun j => Units.mk0 (u j) (p j).ne') j)
  have mem := inc.lower (b i) (subset_span (Set.mem_range_self i))
  rw [← Nat.cast_smul_eq_nsmul ℝ,rescale] at mem
  have pi := p i
  have hi : ((m:ℝ)/u i) • c i ∈ span ℤ (Set.range c) := by
    rw [eq,← mul_smul,div_mul_cancel₀ _ pi.ne',show (⇑c) = fun j => u j • b j from funext eq]
    exact mem
  obtain ⟨k,e⟩ := coordinate c i (div_pos (Nat.cast_pos.mpr inc.pos) pi) hi
  exact ⟨k,(div_eq_iff pi.ne').mp e⟩

theorem first_rational (orbit : Over M N t) (h : Factors t) (rel : Related M N) :
    ∃ a : ℚ, 0 < a ∧ t 0 = a := by
  obtain ⟨b,rfl,rfl⟩ := orbit
  obtain ⟨_,q,p,d⟩ := rel
  have hp : 0 < (q:ℝ) := by exact_mod_cast p
  obtain ⟨k,eq⟩ := left_integer b h hp d.upper
  have kpos : 0 < (k:ℝ) := eq ▸ mul_pos hp (h.pos 0)
  have := Nat.cast_pos.mp kpos
  refine ⟨k/q,by positivity,?_⟩
  rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff hp.ne',mul_comm,eq]

theorem normalized_fits (orbit : Over M N t) (h : Factors t)
    {a : ℚ} (ha : 0 < a) (first : t 0 = a)
    (last : t (Fin.last d) = (n:ℝ) * t 0) : Fits M N n := by
  obtain ⟨b,rfl,rfl⟩ := orbit
  have pos := h.pos 0
  have np : 0 < (n:ℝ) := pos_of_mul_pos_left (last ▸ h.pos _) pos.le
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  rw [Rat.cast_inv,← first,rescale]
  refine ⟨Nat.cast_pos.mp np,?_,?_⟩
  · have le : lattice b (fun _ => (n:ℝ)) ≤ lattice b (fun i => (t 0)⁻¹ * t i) := by
      apply lattice_le
      intro i
      obtain ⟨k,hk⟩ := h.divides i _ (Fin.le_last _)
      refine ⟨k,?_⟩
      rw [← mul_assoc,mul_comm (k:ℝ),mul_assoc,← hk,last,← mul_assoc,mul_comm _ (n:ℝ),
        mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]
    rw [constant] at le
    intro x hx
    apply le
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_mem_dilate np]
    exact hx
  · rw [← one_dilate (span ℤ (Set.range b)),← constant]
    apply lattice_le
    intro i
    obtain ⟨k,hk⟩ := h.divides 0 i (Fin.zero_le _)
    exact ⟨k,by rw [hk,mul_left_comm,inv_mul_cancel₀ pos.ne']⟩

theorem smith_dvd (orbit : Over M N t) (h : Factors t)
    (last : t (Fin.last d) = (n:ℝ) * t 0) (f : Fits M N m) : n ∣ m := by
  obtain ⟨b,rfl,rfl⟩ := orbit
  obtain ⟨q,hq,d⟩ := f
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨i,lo⟩ := left_integer b h hp d.upper
  obtain ⟨j,hi⟩ := right_integer b h hp d
  refine ⟨j*i,?_⟩
  rw [last,mul_left_comm (q:ℝ),lo,mul_left_comm] at hi
  exact_mod_cast hi

/-- All feasible moduli are multiples of the ratio of the two extremes.
The normalization by the first factor actually realizes this ratio. -/
theorem smith_spread (orbit : Over M N t) (h : Factors t) (rel : Related M N) :
    t (Fin.last d) = (spread M N : ℝ) * t 0 ∧ ∀ m, Fits M N m → spread M N ∣ m := by
  obtain ⟨a,pa,first⟩ := first_rational orbit h rel
  obtain ⟨n,last⟩ := h.divides 0 (Fin.last d) (Fin.zero_le _)
  have eq := le_antisymm (normalized_fits orbit h pa first last).bound
    (Nat.le_of_dvd rel.attained.pos (smith_dvd orbit h last rel.attained))
  rw [eq]
  exact ⟨last,fun _ => smith_dvd orbit h last⟩

theorem smith_distance (orbit : Over M N t) (h : Factors t) (rel : Related M N) :
    distance M N = z t (Fin.last d) - z t 0 := by
  rw [distance,z,z,(smith_spread orbit h rel).1,Real.logb_mul
    (Nat.cast_pos.mpr rel.attained.pos).ne' (h.pos 0).ne',add_sub_cancel_right]

end Persistence.Escape
