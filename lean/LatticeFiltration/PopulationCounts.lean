import Std.Tactic

/-!
Chapter CCI. A list has one reduced probability root per marked label.
Repeated roots are counted separately. Unlabelled outcomes are allowed.
-/
namespace LatticeFiltration.PopulationCounts

structure Root where
  num : Nat
  den : Nat
  pos : 0 < den
  reduced : Nat.Coprime den num

def base : List Root → Nat
  | [] => 1
  | p :: ps => Nat.lcm p.den (base ps)

theorem base_pos (ps : List Root) : 0 < base ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih => exact Nat.lcm_pos p.pos ih

def Fits (ps : List Root) (M : Nat) : Prop :=
  ∀ p ∈ ps, ∃ h : Nat, p.den * h = p.num * M

theorem one_iff (p : Root) (M : Nat) :
    (∃ h : Nat, p.den * h = p.num * M) ↔ p.den ∣ M := by
  constructor
  · rintro ⟨h, e⟩
    exact p.reduced.dvd_of_dvd_mul_left ⟨h, e.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨p.num * s, Nat.mul_left_comm _ _ _⟩

/-- Integrality of all the counts is equivalent to one divisibility test. -/
theorem fits_iff (ps : List Root) (M : Nat) : Fits ps M ↔ base ps ∣ M := by
  unfold Fits
  induction ps with
  | nil => simp [base]
  | cons p ps ih =>
    rw [List.forall_mem_cons, one_iff, ih, base, Nat.lcm_dvd_iff]

def count (p : Root) (M : Nat) : Nat := p.num * M / p.den

/-- At any multiple of a fitting population, the scaled count is forced. -/
theorem count_iff (p : Root) {D : Nat} (fit : ∃ k : Nat, p.den * k = p.num * D)
    (s h : Nat) : p.den * h = p.num * (D*s) ↔ h = count p D * s := by
  obtain ⟨k, hk⟩ := fit
  have e : p.den * count p D = p.num * D := Nat.mul_div_cancel' ⟨k, hk.symm⟩
  rw [← Nat.mul_assoc p.num, ← e, Nat.mul_assoc, Nat.mul_left_cancel_iff p.pos]

def total : List Root → Nat → Nat
  | [], _ => 0
  | p :: ps, M => count p M + total ps M

theorem total_scale (ps : List Root) {D : Nat} (fit : Fits ps D) (s : Nat) :
    total ps (D*s) = total ps D * s := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [Fits, List.forall_mem_cons] at fit
    have scaled := (count_iff p fit.1 s (count p D * s)).mpr rfl
    have eq : count p (D*s) = count p D * s := by
      apply (count_iff p fit.1 s _).mp
      exact Nat.mul_div_cancel' ⟨_, scaled.symm⟩
    rw [total, total, Nat.add_mul, eq, ih fit.2]

/-- The capacity test for disjoint supports needs to be made only once.
The population must be positive, including when every count is zero. -/
theorem population_iff (ps : List Root) (M : Nat) :
    (0 < M ∧ Fits ps M ∧ total ps M ≤ M) ↔
    total ps (base ps) ≤ base ps ∧ ∃ s > 0, M = base ps * s := by
  have fit := (fits_iff ps (base ps)).mpr (Nat.dvd_refl _)
  constructor
  · rintro ⟨pos, ok, cap⟩
    obtain ⟨s, rfl⟩ := (fits_iff ps M).mp ok
    have hs := (Nat.mul_pos_iff_of_pos_left (base_pos ps)).mp pos
    rw [total_scale ps fit] at cap
    exact ⟨Nat.le_of_mul_le_mul_right cap hs, s, hs, rfl⟩
  · rintro ⟨cap, s, hs, rfl⟩
    refine ⟨Nat.mul_pos (base_pos ps) hs, (fits_iff ps _).mpr ⟨s, rfl⟩, ?_⟩
    rw [total_scale ps fit]
    exact Nat.mul_le_mul_right s cap

/-- Requiring every outcome to carry a label is independent of scale. -/
theorem exhaustive_iff (ps : List Root) (s : Nat) (hs : 0 < s) :
    total ps (base ps * s) = base ps * s ↔ total ps (base ps) = base ps := by
  have fit := (fits_iff ps (base ps)).mpr (Nat.dvd_refl _)
  rw [total_scale ps fit, Nat.mul_right_cancel_iff hs]

/-- A positive common scale preserves every marked comparison. -/
theorem order_iff (a b s : Nat) (hs : 0 < s) :
    1 + a*s ≤ 1 + b*s ↔ a ≤ b := by
  rw [Nat.add_le_add_iff_left]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hs, Nat.mul_le_mul_right s⟩

/-- In a tied orthogonal block of positive width, the squared quotient
covolume distinguishes all scales unless its base count is zero. -/
theorem block_iff (c s t width : Nat) (hw : 0 < width) :
    (1 + c*s)^width = (1 + c*t)^width ↔ c = 0 ∨ s = t := by
  rw [Nat.pow_left_inj (Nat.ne_of_gt hw), Nat.add_left_cancel_iff]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hc)]
    simp [hc]

end LatticeFiltration.PopulationCounts
