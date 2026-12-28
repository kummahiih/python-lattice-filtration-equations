import New.Reduction.Lattices.TwistedLattice
import New.Spanning.SecondMoment.FewTranslates

/-! For the readable edition of lsernau/grh-lean at 72fead1.
A new block can be carried modulo the *old vectors*, even when the
old vectors themselves need a nontrivial carrier. -/

namespace New
open Matrix Real

variable {S R : Type} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]

theorem PrimePadicIso.Carries.extend {ι : PrimePadicIso}
    {W : Type} [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {y : S → W} {z : R → W}
    {u : Matrix S S ι.integers} {v : Matrix R R ι.integers}
    {a b : ℝ} (hu : ι.Carries u y M a) (w : Matrix R S ι.integers)
    (hv : ((ι.prime : ℕ) : ℝ) ^ (-b) ≤ ‖ι.iso (v.det : ℂ)‖)
    (rel : ∀ i, (∑ k, w i k • y k) + (∑ k, v i k • z k) ∈ M) :
    ι.Carries (fromBlocks u 0 w v) (Sum.elim y z) M (a + b) := by
  constructor
  · rw [det_fromBlocks_zero₁₂, neg_add, rpow_add (mod_cast ι.prime.prop.pos),
      MulMemClass.coe_mul, map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hv (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using rel i

namespace TwistedLattice

open Finset
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T]

def RelativeLe (L : TwistedLattice V T) (y : S → V) (z : R → V) (c : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ l, 0 ≤ f l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, f l * log l ≤ c) ∧
    ∀ ι : PrimePadicIso, ∃ (v : Matrix R R ι.integers) (w : Matrix R S ι.integers),
      ((ι.prime : ℕ) : ℝ) ^ (-f ι.prime) ≤ ‖ι.iso (v.det : ℂ)‖ ∧
      ∀ i, (∑ k, w i k • y k) + (∑ k, v i k • z k) ∈ L.integralVectors ι

/-- Only the added allowance must be uniform. The correction w can
depend on the embedding, but works for all allowed twists at once. -/
theorem IndexLe.extend
    {L : TwistedLattice V T} {y : S → V} {z : R → V} {δ c : ℝ}
    (hy : L.IndexLe y δ) (hz : L.RelativeLe y z c) :
    L.IndexLe (Sum.elim y z) (δ + c) := by
  obtain ⟨f, hf, hs, hz⟩ := hz
  obtain ⟨e, he, sum, carry⟩ := hy
  refine ⟨e + f, fun l ↦ add_nonneg (he l) (hf l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simpa [add_mul, Finset.sum_add_distrib] using add_le_add (sum U hU) (hs U hU)
  · obtain ⟨u, hu⟩ := carry ι
    obtain ⟨v, w, hv, rel⟩ := hz ι
    exact ⟨_, hu.extend w hv rel⟩

omit [DecidableEq S] in
/-- The uniform one-block hypothesis is sufficient, by zero correction. -/
theorem IndexLe.relative {L : TwistedLattice V T} (y : S → V) {z : R → V} {c : ℝ}
    (h : L.IndexLe z c) : L.RelativeLe y z c := by
  obtain ⟨f, hf, hs, hlocal⟩ := h
  refine ⟨f, hf, hs, fun ι ↦ ?_⟩
  obtain ⟨v, hv⟩ := hlocal ι
  exact ⟨v, 0, hv.le_norm_det, fun i ↦ by simpa using hv.sum_smul_mem i⟩

noncomputable def reserve (p : ℕ → ℝ) (d : ℕ) := ∑ i ∈ range d, p (i+1)

lemma reserve_jump {p : ℕ → ℝ} (hp : Antitone p) (e m : ℕ) :
    reserve p e + m * p (e + m) ≤ reserve p (e + m) := by
  unfold reserve
  rw [sum_range_add]
  refine add_le_add le_rfl ?_
  calc (m : ℝ) * p (e + m) = ∑ _i ∈ range m, p (e + m) := by simp
       _ ≤ _ := sum_le_sum fun i hi ↦ hp (by have := mem_range.mp hi; omega)

/-- If the initial average price is at most B, the expenditure
is bounded by B times the number of directions actually acquired.
No positive threshold or lower bound on the selected share is needed. -/
lemma reserve_average {p : ℕ → ℝ} (hp : Antitone p) {d k : ℕ} {δ B : ℝ}
    (used : δ + reserve p d ≤ reserve p (d+k))
    (cap : reserve p (d+k) ≤ ((d : ℝ) + k)*B) : δ ≤ k*B := by
  by_cases h : p d ≤ B
  · have tail : reserve p (d+k) ≤ reserve p d + k*B := by
      unfold reserve
      rw [sum_range_add]
      refine add_le_add le_rfl ?_
      calc _ ≤ ∑ _i ∈ range k, B := sum_le_sum fun i _ ↦ (hp (by omega)).trans h
           _ = _ := by simp
    linarith
  · have lo : (d : ℝ)*p d ≤ reserve p d := by
      simpa [reserve] using reserve_jump hp 0 d
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) d.cast_nonneg]

/-- An independent family meeting the target, with an index certificate.
The local premise prices only the vectors actually appended. P may for
instance require simultaneous shortness at all conjugates. -/
theorem select (L : TwistedLattice V T) (P : V → Prop) (D target : ℕ)
    (p : ℕ → ℝ) (hp : Antitone p)
    (step : ∀ (n : ℕ) (y : Fin n → V), LinearIndependent ℂ y → (∀ i, P (y i)) →
      target < D - n → ∃ (m : ℕ) (z : Fin m → V) (c : ℝ), 0 < m ∧ n + m ≤ D ∧
        LinearIndependent ℂ (Sum.elim y z) ∧ (∀ i, P (z i)) ∧ L.RelativeLe y z c ∧
        c ≤ m * p (D-n)) :
    ∃ (n : ℕ) (y : Fin n → V) (δ : ℝ), LinearIndependent ℂ y ∧ (∀ i, P (y i)) ∧
      D - n ≤ target ∧ L.IndexLe y δ ∧ δ + reserve p (D-n) ≤ reserve p D := by
  let feasible (n : ℕ) := ∃ (y : Fin n → V) (δ : ℝ), LinearIndependent ℂ y ∧
    (∀ i, P (y i)) ∧ L.IndexLe y δ ∧ δ + reserve p (D-n) ≤ reserve p D
  have start : feasible 0 := by
    refine ⟨Fin.elim0, 0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i,
      ⟨0, by simp, by simp, fun ι ↦ ⟨1, by simp, fun i ↦ Fin.elim0 i⟩⟩, by simp⟩
  classical
  let A := (range (D+1)).filter feasible
  have hA : A.Nonempty := ⟨0, by simp [A, start]⟩
  let n := A.max' hA
  obtain ⟨y, δ, ind, good, idx, bound⟩ := (mem_filter.mp (A.max'_mem hA)).2
  refine ⟨n, y, δ, ind, good, ?_, idx, bound⟩
  by_contra! h
  obtain ⟨m, z, c, pos, fit, hi, hz, rel, cheap⟩ := step n y ind good h
  have larger : n + m ∈ A := by
    let i : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), Sum.elim y z ∘ i, δ+c,
      hi.comp i i.injective, fun j ↦ ?_, .of_comp_equiv i.symm ?_, ?_⟩
    · simp only [Function.comp_apply]
      cases i j with
      | inl a => exact good a
      | inr b => exact hz b
    · simpa [Function.comp_assoc] using idx.extend rel
    · have jump := reserve_jump hp (D-(n+m)) m
      rw [show D-(n+m)+m = D-n by omega] at jump
      linarith
  exact (Nat.not_lt_of_le (le_max' A _ larger)) (Nat.lt_add_of_pos_right pos)

/-- A linear continuation below the stopping threshold pays for overshoot. -/
noncomputable def potential (a t : ℝ) :=
  if t ≤ 2*a then t/a else 2 + log ((t-a)/a)

lemma potential_step {a e d : ℝ} (ha : 0 < a) (ed : e ≤ d) :
    (d-e) / max a (d-a) ≤ potential a d - potential a e := by
  by_cases hd : d ≤ 2*a
  · rw [potential, ite_eq_left hd, potential, ite_eq_left (ed.trans hd),
      max_eq_left (by linarith), sub_div]
  have pos : 0 < d-a := by linarith
  rw [potential, ite_eq_right hd, max_eq_right (by linarith)]
  by_cases he : e ≤ 2*a
  · rw [potential, ite_eq_left he, log_div pos.ne' ha.ne']
    have h := log_le_sub_one_of_pos (div_pos ha pos)
    rw [log_div ha.ne' pos.ne'] at h
    have low := div_le_div_of_nonneg_left (sub_nonneg.mpr he) ha (show a ≤ d-a by linarith)
    rw [show (d-e)/(d-a) = 1 - a/(d-a) + (2*a-e)/(d-a) by field_simp; ring]
    rw [show (2*a-e)/a = 2-e/a by field_simp] at low
    linarith
  · have pe : 0 < e-a := by linarith
    have h := log_le_sub_one_of_pos (div_pos pe pos)
    rw [log_div pe.ne' pos.ne'] at h
    rw [potential, ite_eq_right he, log_div pos.ne' ha.ne', log_div pe.ne' ha.ne',
        show (d-e)/(d-a) = 1 - (e-a)/(d-a) by field_simp; ring]
    linarith

lemma reserve_le {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (D : ℕ) :
    reserve (fun t ↦ B / max a (t-a)) D ≤ B * potential a D := by
  induction D with
  | zero => simp [reserve, potential, ha.le]
  | succ D ih =>
    have step := mul_le_mul_of_nonneg_left
      (potential_step ha (show (D : ℝ) ≤ ↑(D+1 : ℕ) by simp)) hB
    rw [mul_sub, ← mul_div_assoc, show ((↑(D+1 : ℕ) : ℝ) - ↑D) = 1 by push_cast; ring,
      mul_one] at step
    unfold reserve at *
    rw [sum_range_succ]
    exact (add_le_add ih step).trans_eq (by ring)

/-- The source size n can depend on the state. The allowance can be
shared with the previously selected vectors, or supplied independently. -/
theorem select_of_spread (L : TwistedLattice V T) (P : V → Prop) (D : ℕ)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hD : 2*a < D)
    (step : ∀ (k : ℕ) (y : Fin k → V), LinearIndependent ℂ y → (∀ i, P (y i)) →
      2*a < (↑(D-k : ℕ) : ℝ) → ∃ (m : ℕ) (z : Fin m → V) (n : ℝ), 0 < n ∧ k + m ≤ D ∧
        LinearIndependent ℂ (Sum.elim y z) ∧ (∀ i, P (z i)) ∧ L.RelativeLe y z (n*C) ∧
        n * (↑(D-k : ℕ) - a) ≤ 2 * D * (m : ℝ)) :
    ∃ (k : ℕ) (y : Fin k → V) (δ : ℝ), LinearIndependent ℂ y ∧ (∀ i, P (y i)) ∧
      (↑(D-k : ℕ) : ℝ) ≤ 2*a ∧ L.IndexLe y δ ∧
      δ ≤ 2 * k * C * (2 + log ((D-a)/a)) := by
  let p : ℕ → ℝ := fun t ↦ 2*D*C / max a (t-a)
  have nonneg : 0 ≤ 2 * D * C := by positivity
  have anti : Antitone p := fun i j h ↦ div_le_div_of_nonneg_left nonneg
    (ha.trans_le (le_max_left ..)) (max_le_max le_rfl (sub_le_sub (Nat.cast_le.mpr h) le_rfl))
  have active (d : ℕ) : 2*a < d ↔ ⌊2*a⌋₊ < d := (Nat.floor_lt (by positivity)).symm
  obtain ⟨k, y, δ, ind, good, stop, idx, bound⟩ :=
    L.select P D ⌊2*a⌋₊ p anti (by
      intro k y ind good h
      have hd := (active _).mpr h
      obtain ⟨m, z, n, hn, fit, hi, hz, cost, gain⟩ := step k y ind good hd
      have pos : 0 < (↑(D-k : ℕ) : ℝ) - a := by linarith
      refine ⟨m, z, n*C, Nat.pos_of_ne_zero ?_, fit, hi, hz, cost, ?_⟩
      · intro hm
        have := mul_pos hn pos
        simp [hm] at gain
        linarith
      · dsimp [p]
        rw [max_eq_right (by linarith), ← mul_div_assoc, le_div_iff₀ pos]
        nlinarith [mul_le_mul_of_nonneg_right gain hC])
  refine ⟨k, y, δ, ind, good, le_of_not_gt fun h ↦ stop.not_gt ((active _).mp h), idx, ?_⟩
  have h := reserve_le ha nonneg D
  rw [potential, ite_eq_right hD.not_ge] at h
  let B := 2 * C * (2 + log ((D-a)/a))
  have bpos : 0 ≤ B := by
    have := Real.log_nonneg ((one_le_div ha).mpr (show a ≤ (D : ℝ)-a by linarith))
    unfold B
    positivity
  have cap : reserve p D ≤ D*B := h.trans_eq (by unfold B; ring)
  have expense : δ ≤ (D - (D-k) : ℕ)*B := by
    apply reserve_average (d := D-k) anti
    · rwa [Nat.add_sub_of_le (Nat.sub_le D k)]
    · rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.sub_le D k)]
      exact cap
  exact expense.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show D - (D-k) ≤ k by omega)) bpos).trans_eq (by unfold B; ring))

end TwistedLattice
end New

namespace New.TwistedLattice
open Module Submodule Real
variable {V T W S : Type} [AddCommGroup V] [Module ℂ V] [One T] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]

/-- Selection directly from spread maps and short images of a large subspace.
The block allowance only needs to hold for independent lists of short forms.
The full source dimension occurs on both sides, so it cancels. -/
theorem select_images (L : TwistedLattice V T) (A : S → W →ₗ[ℂ] V)
    (R : Submodule ℂ W) (short : S → Set V) {ε η C : ℝ} (hC : 0 ≤ C)
    (hη : 0 < η) (hsmall : 4*η < 1) (hD : 0 < finrank ℂ V)
    (spread : IsSpread A ε)
    (large : (1 + ε - η) * (finrank ℂ W : ℝ) ≤ finrank ℂ R)
    (spans : ∀ i, R.map (A i) ≤ span ℂ (short i))
    (charge : ∀ i (m : ℕ) (z : Fin m → V), LinearIndependent ℂ z →
      (∀ j, z j ∈ short i) → L.IndexLe z (finrank ℂ W * C)) :
    ∃ (k : ℕ) (y : Fin k → V) (δ : ℝ), LinearIndependent ℂ y ∧
      (∀ i, ∃ s, y i ∈ short s) ∧ (1 - 4*η) * (finrank ℂ V : ℝ) ≤ k ∧ L.IndexLe y δ ∧
      δ ≤ 2 * k * C * (2 + log ((1-2*η)/(2*η))) := by
  let D := finrank ℂ V
  have pos : 0 < (D : ℝ) := by exact_mod_cast hD
  have small : 2 * (2*η*D) < (D : ℝ) := by nlinarith
  obtain ⟨k, y, δ, ind, mem, stop, idx, bound⟩ :=
    L.select_of_spread (fun v ↦ ∃ s, v ∈ short s) D (by positivity) hC small (by
      intro k y ind _ _
      let U := span ℂ (Set.range y)
      have dim : finrank ℂ U = k := by simp [U, finrank_span_eq_card ind]
      obtain ⟨i, hi⟩ := spread U
      let F := U.mkQ.comp ((A i).domRestrict R)
      let Z := span ℂ (U.mkQ '' short i)
      have sub : LinearMap.range F ≤ Z := by
        dsimp only [Z]
        rw [Submodule.span_image]
        rintro _ ⟨r, rfl⟩
        exact ⟨A i r, spans i ⟨r, r.prop, rfl⟩, rfl⟩
      have ker : finrank ℂ (LinearMap.ker F) ≤ finrank ℂ (U.comap (A i)) := by
        let j : LinearMap.ker F →ₗ[ℂ] U.comap (A i) :=
          (R.subtype.comp (LinearMap.ker F).subtype).codRestrict _ fun x ↦
            (Submodule.Quotient.mk_eq_zero U).mp x.prop
        exact LinearMap.finrank_le_finrank_of_injective (f := j) fun _ _ h ↦ by
          have eq := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext eq)
      have count : (finrank ℂ R : ℝ) ≤ finrank ℂ Z + (finrank ℂ (U.comap (A i)) : ℝ) := by
        exact_mod_cast (F.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add (finrank_mono sub) ker))
      obtain ⟨w, hw, -, iw⟩ := exists_fun_fin_finrank_span_eq ℂ (U.mkQ '' short i)
      choose z hz e using hw
      have li : LinearIndependent ℂ (Sum.elim y z) :=
        (linearIndependent_span ind).sumElim_of_quotient z (by
          change LinearIndependent ℂ (U.mkQ ∘ z)
          rwa [show U.mkQ ∘ z = w from funext e])
      have fits : k + finrank ℂ Z ≤ D := by simpa [D, Z] using li.fintype_card_le_finrank
      have iz : LinearIndependent ℂ z := li.comp Sum.inr Sum.inr_injective
      refine ⟨finrank ℂ Z, z, finrank ℂ W, by exact_mod_cast finrank_pos, fits, li,
        fun j ↦ ⟨i, hz j⟩, (charge i _ z iz hz).relative y, ?_⟩
      change (finrank ℂ (U.comap (A i)) : ℝ) ≤ ((1 + (finrank ℂ U : ℝ) / D) / 2 + ε) *
        (finrank ℂ W : ℝ) at hi
      rw [dim] at hi
      rw [Nat.cast_sub (by omega : k ≤ D)]
      have h := mul_le_mul_of_nonneg_left hi pos.le
      have e : (D : ℝ) * ((k : ℝ) / D) = k := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (large.trans count) pos.le,
        congrArg (· * (finrank ℂ W : ℝ)) e])
  refine ⟨k, y, δ, ind, mem, ?_, idx, ?_⟩
  · have le : k ≤ D := by simpa [D] using ind.fintype_card_le_finrank
    rw [Nat.cast_sub le] at stop
    change (1 - 4*η) * (D : ℝ) ≤ k
    linarith
  · rw [show ((D : ℝ)-2*η*D)/(2*η*D) = (1-2*η)/(2*η) by field_simp] at bound
    exact bound

end New.TwistedLattice

namespace New.TwistedLattice
open Real

/-- Use the product formula twice, once on the selected family alone.
Neither the main height H nor the shortness exponent has a sign assumption. -/
theorem compare_at_rank {D k : ℕ} {H R E A δ V B : ℝ}
    (hk : 0 < (k : ℝ)) (hd : k ≤ D)
    (floor : 0 ≤ V + 2*δ)
    (long : D * (H-A) ≤ V + 2*δ)
    (short : V ≤ k * (H-R+E))
    (index : δ ≤ k * B) : R ≤ E + A + 2*B := by
  have lower : (k : ℝ)*(H-A) ≤ V + 2*δ := by
    rcases le_total 0 (H-A) with pos | neg
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) pos).trans long
    · exact (mul_nonpos_of_nonneg_of_nonpos hk.le neg).trans floor
  apply le_of_mul_le_mul_left _ hk
  linarith

/-- Conversion at the arithmetic scale, independent of all dimensions. -/
lemma log_price {B C : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ C)
    (small : 4 * (exp B ^ 2)⁻¹ < 1) :
    2 * C * (2 + log ((1 - 2 * (exp B ^ 2)⁻¹) / (2 * (exp B ^ 2)⁻¹))) ≤
      6 * (C * B) := by
  have p : 0 < (exp B ^ 2)⁻¹ := by positivity
  have l : log ((1 - 2 * (exp B ^ 2)⁻¹) / (2 * (exp B ^ 2)⁻¹)) ≤ 2*B := by
    rw [log_le_iff_le_exp (div_pos (by linarith) (by positivity)), show exp (2*B) = exp B ^ 2 by rw [two_mul, exp_add, sq],
      div_le_iff₀ (by positivity), mul_left_comm, mul_inv_cancel₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (show 2 + log ((1 - 2 * (exp B ^ 2)⁻¹) /
    (2 * (exp B ^ 2)⁻¹)) ≤ 3*B by linarith) hC]

end New.TwistedLattice

namespace New.TwistedLattice
open Module Submodule Real

/-- The selected-rank argument with a full source and a normalized map on
a subspace. The last premise is the interface to the two height bounds.
All index, rank and span manipulations happen before the comparison. -/
theorem compare_images {V T W S : Type} [AddCommGroup V] [Module ℂ V] [One T]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Nontrivial W] (L : TwistedLattice V T) (A : S → W →ₗ[ℂ] V)
    (R : Submodule ℂ W) (F : S → R →ₗ[ℂ] V) (short : Set R)
    {ε B C H E X : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ C) (hE : E = C * B)
    (small : 4 * (exp B ^ 2)⁻¹ < 1) (dim : 0 < finrank ℂ V)
    (spread : IsSpread A ε)
    (large : (1 + ε - (exp B ^ 2)⁻¹) * (finrank ℂ W : ℝ) ≤ finrank ℂ R)
    (range_eq : ∀ s, (F s).range = R.map (A s)) (spans : span ℂ short = ⊤)
    (charge : ∀ s (k : ℕ) (y : Fin k → V), (∀ i, y i ∈ F s '' short) →
      L.IndexLe y (finrank ℂ W * C))
    (bounds : ∀ {k : ℕ} {y : Fin k → V} {δ : ℝ}, LinearIndependent ℂ y →
      (1 - 4 / exp B ^ 2) * finrank ℂ V ≤ k → L.IndexLe y δ →
      (∀ i, ∃ s, y i ∈ F s '' short) →
      0 ≤ k * (H-X+E) + 2*δ ∧ finrank ℂ V * (H-3*E) ≤ k * (H-X+E) + 2*δ) :
    X ≤ 16 * E := by
  obtain ⟨k, y, δ, ind, mem, many, idx, price⟩ :=
    L.select_images A R (fun s ↦ F s '' short) hC (by positivity) small dim spread large
      (fun s ↦ by rw [span_image, spans, Submodule.map_top, range_eq])
      (fun s k y _ ↦ charge s k y)
  obtain ⟨floor, long⟩ := bounds ind (by rwa [div_eq_mul_inv]) idx mem
  have hk : 0 < (k : ℝ) := lt_of_lt_of_le (mul_pos (sub_pos.mpr small) (Nat.cast_pos.mpr dim)) many
  have hd : k ≤ finrank ℂ V := by simpa using ind.fintype_card_le_finrank
  have rate : δ ≤ k * (6*E) := by
    rw [hE]
    linarith [mul_le_mul_of_nonneg_left (log_price hB hC small) (Nat.cast_nonneg (α := ℝ) k)]
  have result := compare_at_rank (R := X) (E := E) hk hd floor long (le_refl _) rate
  linarith

end New.TwistedLattice

namespace New.TwistedLattice

/-- On the support, the loss itself absorbs rounding. Outside the
support both the gain and the loss vanish. The q here is an exponent. -/
lemma round_loss {G L : ℝ} (support : (G = 0 ∧ L = 0) ∨ 1 ≤ L) :
    L - G ≤ -(⌊G - L⌋ : ℝ) ∧ -(⌊G - L⌋ : ℝ) ≤ 2*L - G := by
  rcases support with ⟨rfl, rfl⟩ | h
  · simp
  constructor
  · linarith [Int.floor_le (G-L)]
  · linarith [Int.lt_floor_add_one (G-L)]

end New.TwistedLattice
