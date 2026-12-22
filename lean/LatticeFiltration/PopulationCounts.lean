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

/-- Classify the population and the number of unlabelled outcomes together.
The capacity check prevents truncated subtraction from hiding overfill. -/
theorem unlabelled_iff (ps : List Root) (M U : Nat) :
    (0 < M ∧ Fits ps M ∧ total ps M + U = M) ↔
    total ps (base ps) ≤ base ps ∧
      ∃ s > 0, M = base ps * s ∧ U = (base ps - total ps (base ps)) * s := by
  have fit := (fits_iff ps (base ps)).mpr (Nat.dvd_refl _)
  constructor
  · rintro ⟨pos, ok, fill⟩
    obtain ⟨cap, s, hs, rfl⟩ := (population_iff ps M).mp ⟨pos, ok, by omega⟩
    refine ⟨cap, s, hs, rfl, ?_⟩
    rw [total_scale ps fit] at fill
    rw [Nat.sub_mul]
    omega
  · rintro ⟨cap, s, hs, rfl, rfl⟩
    obtain ⟨pos, ok, bound⟩ := (population_iff ps (base ps * s)).mpr ⟨cap, s, hs, rfl⟩
    refine ⟨pos, ok, ?_⟩
    rw [Nat.sub_mul, ← total_scale ps fit]
    omega

/-- Read either a squared length minus one or an unlabelled count.
At zero base count only zero works, at every positive scale.
Otherwise the quotient must be exact and fixes the scale. -/
theorem reading_iff (c n s : Nat) :
    (0 < s ∧ c * s = n) ↔
    (c = 0 ∧ n = 0 ∧ 0 < s) ∨ (0 < c ∧ 0 < n ∧ c ∣ n ∧ s = n / c) := by
  by_cases hc : c = 0
  · simp [hc, and_comm, eq_comm]
  have pos := Nat.pos_of_ne_zero hc
  constructor
  · rintro ⟨hs, e⟩
    have dvd : c ∣ n := ⟨s, e.symm⟩
    have prod : c * (n / c) = n := Nat.mul_div_cancel' dvd
    exact Or.inr ⟨pos, e ▸ Nat.mul_pos pos hs, dvd,
      (Nat.mul_left_cancel_iff pos).mp (e.trans prod.symm)⟩
  · rintro (⟨zero, _⟩ | ⟨_, hn, dvd, rfl⟩)
    · exact (hc zero).elim
    · have prod : c * (n / c) = n := Nat.mul_div_cancel' dvd
      exact ⟨(Nat.mul_pos_iff_of_pos_left pos).mp (by rwa [prod]), prod⟩

/-- Recover the scale from a squared axis length, including the unit offset.
The first alternative gives no restriction beyond positivity of the scale. -/
theorem length_iff (c L s : Nat) :
    (0 < s ∧ 1 + c*s = L) ↔
    (c = 0 ∧ L = 1 ∧ 0 < s) ∨ (0 < c ∧ 1 < L ∧ c ∣ (L-1) ∧ s = (L-1) / c) := by
  by_cases h : L = 0
  · subst L
    omega
  rw [show 1 + c*s = L ↔ c*s = L-1 by omega, reading_iff]
  omega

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

/-- One zero root followed by three labels of probability 1/46 each. -/
def sieveRoots : List Root :=
  let p : Root := ⟨1, 46, by decide, by decide⟩
  [⟨0, 1, by decide, by decide⟩, p, p, p]

theorem sieve_iff (M U : Nat) :
    (0 < M ∧ Fits sieveRoots M ∧ total sieveRoots M + U = M) ↔
      ∃ s > 0, M = 46 * s ∧ U = 43 * s := by
  rw [unlabelled_iff, show base sieveRoots = 46 by decide,
    show total sieveRoots 46 = 3 by decide]
  exact ⟨And.right, fun h => ⟨by decide, h⟩⟩

theorem sieve_counts (s : Nat) :
    sieveRoots.map (fun p => count p (46*s)) = [0, s, s, s] := by
  simp [sieveRoots, count, Nat.mul_div_cancel_left s (by decide : 0 < 46)]

end LatticeFiltration.PopulationCounts
