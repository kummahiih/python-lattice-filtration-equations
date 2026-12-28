import New.Reduction.Lattices.TwistedLattice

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
      δ ≤ 2 * D * C * (2 + log ((D-a)/a)) := by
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
  have r : 0 ≤ reserve p (D-k) := sum_nonneg fun i _ ↦ div_nonneg nonneg (ha.le.trans (le_max_left ..))
  exact le_trans (le_add_of_nonneg_right r) (bound.trans h)

end TwistedLattice
end New
