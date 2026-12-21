import LatticeFiltration.Sieve.Walker

/-!
The two-walker experiment on quadratic row lengths. For an odd constant,
each observed prefix lifts along just one of the two possible residues.
Euler's constant term 41 allows arbitrarily long prefixes but rules out
complete runs. The parameter t ranges over all natural numbers.
-/
namespace Sieve.Polynomial
open Sieve.Walker

/-- Choose graph size n times this value to realize the requested row length. -/
def row (c t : Nat) := t*t+t+c

/-- The low digits are obtained by halving the actual graph. -/
theorem walker_prefix_iff (c t d n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    allOnes d (n * row c t) n ↔ 2^d ∣ row c t + 1 := by
  rw [all_ones_iff d _ n hn ho, Nat.mul_div_cancel_left _ (by omega : 0 < n)]

/-- A complete run also requires that the row has disappeared. -/
theorem probability_iff (L : Nat → Nat) (c t d n : Nat) (hn : 3 ≤ n)
    (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    rootRun L d (n * row c t) n ↔ row c t + 1 = 2^d := by
  rw [probability_run_iff L d _ n hn ho hL, Nat.mul_div_cancel_left _ (by omega : 0 < n)]
  have := Nat.two_pow_pos d
  omega

/-- Adding 2^d changes the quotient by 2t + 1 + 2^d, an odd number. -/
private theorem next_power (c t d : Nat) (hd : 1 ≤ d) (h : 2^d ∣ row c t + 1) :
    (2^(d+1) ∣ row c (t+2^d) + 1) ↔ ¬ 2^(d+1) ∣ row c t + 1 := by
  obtain ⟨q,hq⟩ := h
  have shift : row c (t + 2^d) + 1 = 2^d * (q + 2*t + 1 + 2^d) := by
    calc
      _ = row c t + 1 + 2^d * (2*t + 1 + 2^d) := by unfold row; grind
      _ = _ := by rw [hq]; grind
  have even : 2 ∣ 2^d := Nat.pow_dvd_pow 2 hd
  rw [Nat.pow_succ, shift, hq, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos d),
      Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos d)]
  omega

/-- For d positive, exactly one candidate preserves the next one. -/
theorem prefix_lift (c t d n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) (hd : 1 ≤ d)
    (h : allOnes d (n * row c t) n) :
    allOnes (d+1) (n * row c (t+2^d)) n ↔ ¬ allOnes (d+1) (n * row c t) n := by
  rw [walker_prefix_iff _ _ _ n hn ho] at h
  rw [walker_prefix_iff _ _ _ n hn ho, walker_prefix_iff _ _ _ n hn ho]
  exact next_power c t d hd h

private theorem odd_start (c p : Nat) (hc : c % 2 = 1) (hp : p < 2) :
    2 ∣ row c p + 1 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold row <;> omega

/-- For every depth and either parity there is a representative below 2^d. -/
theorem prefix_exists (c d p n : Nat) (hc : c % 2 = 1) (hd : 1 ≤ d)
    (hp : p < 2) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ t, t < 2^d ∧ t % 2 = p ∧ allOnes d (n * row c t) n := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d
      refine ⟨p,hp,Nat.mod_eq_of_lt hp,?_⟩
      rw [walker_prefix_iff _ _ _ n hn ho]
      exact odd_start c p hc hp
    obtain ⟨t,ht,parity,obs⟩ := ih (by omega)
    rw [Nat.pow_succ]
    by_cases keep : allOnes (d+1) (n * row c t) n
    · exact ⟨t, by omega, parity, keep⟩
    have even : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (show 1 ≤ d by omega)
    exact ⟨t + 2^d, by omega, by omega, (prefix_lift c t d n hn ho (by omega) obs).mpr keep⟩

private theorem order_unique (c t u d : Nat) (htu : u ≤ t)
    (ht : t < 2^d) (hp : t % 2 = u % 2)
    (ha : 2^d ∣ row c t + 1) (hb : 2^d ∣ row c u + 1) : t = u := by
  have delta : row c t + 1 = row c u + 1 + (t-u)*(t+u+1) := by
    have := Nat.sub_add_cancel htu
    unfold row
    grind
  have cop : Nat.Coprime 2 (t+u+1) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, show (t+u+1)%2 = 1 by omega]
    decide
  rw [delta, ← Nat.dvd_add_iff_right hb] at ha
  have divides := (cop.pow_left d).dvd_of_dvd_mul_right ha
  have := Nat.eq_zero_of_dvd_of_lt divides (show t-u < 2^d by omega)
  omega

/-- Two representatives with equal parity agree because their difference
is multiplied by the odd factor t + u + 1 in the difference of row lengths. -/
theorem prefix_unique (c t u d n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (ht : t < 2^d) (hu : u < 2^d) (hp : t % 2 = u % 2)
    (ha : allOnes d (n * row c t) n) (hb : allOnes d (n * row c u) n) : t = u := by
  rw [walker_prefix_iff _ _ _ n hn ho] at ha hb
  rcases Nat.le_total u t with hut | htu
  · exact order_unique c t u d hut ht hp ha hb
  · exact (order_unique c u t d htu hu hp.symm hb ha).symm

private def residues : List Nat := [1,2,4,8,16,32]

private theorem powers_cycle (d : Nat) : 2^d % 63 ∈ residues := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    simp only [residues, List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Kernel reduction over the 63 input residues excludes the entire cycle. -/
private theorem residue_table : ∀ i : Fin 63, (row 41 i.val + 1) % 63 ∉ residues := by
  decide

private theorem row_mod (c t m : Nat) :
    (row c (t % m) + 1) % m = (row c t + 1) % m := by
  unfold row
  rw [Nat.add_mod _ 1, Nat.add_mod (t*t+t+c) 1, Nat.add_mod _ c,
      Nat.add_mod (t*t+t) c, Nat.add_mod _ (t%m), Nat.add_mod (t*t) t,
      Nat.mul_mod (t%m) (t%m), Nat.mul_mod t t]
  simp only [Nat.mod_mod]

/-- A full period of the parameter suffices for any fixed depth. -/
theorem prefix_period (c t d n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    allOnes d (n * row c (t % 2^d)) n ↔ allOnes d (n * row c t) n := by
  rw [walker_prefix_iff _ _ _ n hn ho, walker_prefix_iff _ _ _ n hn ho,
      Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, row_mod]

/-- The quadratic t² + t + 42 misses every power of two modulo 63. -/
theorem euler_not_power (t d : Nat) : row 41 t + 1 ≠ 2^d := by
  intro h
  have bad := residue_table ⟨t%63, Nat.mod_lt _ (by decide)⟩
  have yes := powers_cycle d
  rw [← h, ← row_mod] at yes
  exact bad yes

/-- No graph size obtained from this quadratic can give a complete run. -/
theorem euler_never_complete (L : Nat → Nat) (t d n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    ¬ rootRun L d (n * row 41 t) n := by
  rw [probability_iff L 41 t d n hn ho hL]
  exact euler_not_power t d

/-- At every scale before the cutoff the observation uses the probability
roots with the denominator for that graph size. No stopping condition is imposed. -/
theorem probability_prefix_iff (L : Nat → Nat) (d N n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    allOnes d N n ↔ ∀ j, j < d → rootOne (N/2^j) n (L (N/2^j)) := by
  induction d generalizing N with
  | zero => simp [allOnes]
  | succ d ih =>
    rw [allOnes, ← root_one_iff _ _ (L N) hn ho (hL N), ih]
    constructor
    · rintro ⟨first, rest⟩ (_|j) hj
      · simpa using first
      · simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2] using
          rest j (by omega)
    · intro obs
      refine ⟨by simpa using obs 0 (by omega), ?_⟩
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2] using
        obs (j+1) (by omega)

/-- At either parameter parity the walker can see ones for any requested
number of steps. These witnesses still have a live row at that depth, and
no number of steps will give a complete run. -/
theorem euler_live_prefix (L : Nat → Nat) (d p n : Nat) (hd : 1 ≤ d) (hp : p < 2)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    ∃ t, t < 2^d ∧ t % 2 = p ∧
      (∀ j, j < d → rootOne ((n * row 41 t)/2^j) n (L ((n * row 41 t)/2^j))) ∧
      n ≤ (n * row 41 t)/2^d ∧ (∀ k, ¬ rootRun L k (n * row 41 t) n) := by
  obtain ⟨t, ht, par, obs⟩ := prefix_exists 41 d p n (by decide) hd hp hn ho
  refine ⟨t, ht, par, (probability_prefix_iff L d _ n hn ho hL).mp obs, ?_,
    fun k => euler_never_complete L t k n hn ho hL⟩
  apply Nat.le_of_not_gt
  intro gone
  have eq := (walker_iff_mersenne d _ n hn ho).mp ⟨obs,gone⟩
  exact euler_never_complete L t d n hn ho hL ((probability_run_iff L d _ n hn ho hL).mpr eq)

end Sieve.Polynomial
