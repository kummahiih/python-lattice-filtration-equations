import LatticeFiltration.TiedRoots.Harmonic

/-! Exact pairs of first-step roots. The sieve interprets these counts
for odd live rows. The arithmetic identities do not require oddness. -/

namespace LatticeFiltration.RootCollisions

open TiedRoots

/-- Retained and deleted counts divided by the directed edge total. -/
def roots (n N : Nat) : Rat × Rat :=
  ((((N / n + 1) / 2 : Nat) : Rat) / ((2 * E N : Nat) : Rat),
   ((N / n / 2 : Nat) : Rat) / ((2 * E N : Nat) : Rat))

private theorem fraction {a b s t : Nat} (hs : 0 < s) (ht : 0 < t) :
    (a : Rat) / ((2 * s : Nat) : Rat) = (b : Rat) / ((2 * t : Nat) : Rat) ↔
      a*t = b*s := by
  have cmp := Rat.divInt_eq_divInt_iff (n₁:=(a : Int)) (n₂:=(b : Int))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < 2*s)))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < 2*t)))
  simp only [Rat.divInt_eq_div, Rat.intCast_natCast, ← Int.natCast_mul, Int.ofNat_inj] at cmp
  rw [cmp, Nat.mul_left_comm a, Nat.mul_left_comm b]
  omega

/-- A gap of zero or one cannot scale between different positive masses. -/
private theorem gap {a b c d s t : Nat} (hs : 0 < s) (lt : s < t)
    (ha : a = b ∨ a = b+1) (hc : c = d ∨ c = d+1)
    (top : a*t = c*s) (bot : b*t = d*s) : a = b ∧ c = d := by
  rcases ha with h | h <;> rcases hc with k | k <;>
    rw [h, k] at top <;> (try simp only [Nat.succ_mul] at top) <;> omega

/-- Across distinct cutoffs a repeated reading must be a tie.
The remaining test is a single cross product. -/
theorem collision_iff {N M : Nat} (hN : 1 < N) (lt : N < M) (n : Nat) :
    roots n N = roots n M ↔
      N/n % 2 = 0 ∧ M/n % 2 = 0 ∧ (N/n/2)*E M = (M/n/2)*E N := by
  have pos : 0 < E N := Nat.lt_of_le_of_lt (Nat.zero_le _) (E_strict (by decide) hN)
  have increase := E_strict (by omega) lt
  simp only [roots, Prod.mk.injEq, fraction pos (Nat.lt_trans pos increase)]
  constructor
  · rintro ⟨top,bot⟩
    have := gap pos increase (by omega) (by omega) top bot
    exact ⟨by omega, by omega, bot⟩
  · rintro ⟨p,q,bot⟩
    rw [show (N/n+1)/2 = N/n/2 by omega, show (M/n+1)/2 = M/n/2 by omega]
    exact ⟨bot, bot⟩

/-- If both rows tie then the deleted count on row n is either three
times that on row 3n or one more. The second case fixes the scale. -/
theorem triple_row_iff {N M : Nat} (hN : 1 < N) (lt : N < M) (n : Nat) :
    roots n N = roots n M ∧ roots (3*n) N = roots (3*n) M ↔
      N/n % 6 = 0 ∧ M/n % 6 = 0 ∧ (N/n/6)*E M = (M/n/6)*E N := by
  rw [collision_iff hN lt, collision_iff hN lt, Nat.mul_comm 3 n,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul (N/n) 3 2, Nat.div_div_eq_div_mul (M/n) 3 2]
  change ((N/n%2 = 0 ∧ M/n%2 = 0 ∧ (N/n/2)*E M = (M/n/2)*E N) ∧
    (N/n/3%2 = 0 ∧ M/n/3%2 = 0 ∧ (N/n/6)*E M = (M/n/6)*E N)) ↔ _
  constructor
  · rintro ⟨⟨p,q,small⟩,⟨r,s,large⟩⟩
    have pos : 0 < E N := Nat.lt_of_le_of_lt (Nat.zero_le _) (E_strict (by decide) hN)
    have scaled : 3*(N/n/6)*E M = 3*(M/n/6)*E N := by rw [Nat.mul_assoc, large, Nat.mul_assoc]
    have := gap pos (E_strict (by omega) lt) (by omega) (by omega) small scaled
    exact ⟨by omega, by omega, large⟩
  · rintro ⟨p,q,large⟩
    refine ⟨⟨by omega, by omega, ?_⟩,⟨by omega, by omega, large⟩⟩
    rw [show N/n/2 = 3*(N/n/6) by omega, show M/n/2 = 3*(M/n/6) by omega,
      Nat.mul_assoc, large, Nat.mul_assoc]

/-- The first term is x. Each further summand is at most x/2. -/
private theorem short_sum (x s : Nat) : 2*A x s ≤ (s+1)*x := by
  induction s with
  | zero => simp [A, total]
  | succ s ih =>
    cases s with
    | zero => simp [A, total]
    | succ k =>
      have bound : x/(k+2) ≤ x/2 := Nat.div_le_div_left (by omega) (by decide)
      rw [show A x (k+2) = A x (k+1) + x/(k+2) by rfl, Nat.succ_mul (k+1+1) x]
      omega

private theorem sqrt_bound {x m : Nat} (h : m*m ≤ x) : m ≤ x.sqrt := by
  by_cases k : x.sqrt < m
  · have upper := Nat.mul_le_mul k k
    have := Nat.lt_succ_sqrt x
    omega
  · omega

/-- At a collision let s be the integer square root of the lower cutoff.
The strip slope (2*A x s - x)/x uses only the floors at x. The existing
harmonic estimate with denominator x bounds the sum at y. -/
theorem scale_bound {x y a : Nat} (hx : 1 < x) (lt : x < y) (ha : 0 < a)
    (eq : roots a x = roots a y) :
    E y*x.sqrt ≤ E x*x.sqrt + 2*E x + E y*(a-1) := by
  let s := x.sqrt
  have hs : 0 < s := sqrt_bound (m := 1) (by omega)
  obtain ⟨p,q,mass⟩ := (collision_iff hx lt a).mp eq
  have counts : E y * (x/a) = E x * (y/a) := by
    rw [show x/a = 2*(x/a/2) by omega, show y/a = 2*(y/a/2) by omega,
      Nat.mul_left_comm, Nat.mul_left_comm (E x), Nat.mul_comm (E y), mass, Nat.mul_comm (E x)]
  have shift : E y*x ≤ E x*y + E y*(a-1) := by
    have rem := Nat.mul_le_mul_left (E y) (show x%a ≤ a-1 by have := Nat.mod_lt x ha; omega)
    have cut := Nat.mul_le_mul_left (E x) (Nat.div_mul_le_self y a)
    calc
      E y*x = E y*(a*(x/a) + x%a) := by rw [Nat.div_add_mod]
      _ = E x*(y/a*a) + E y*(x%a) := by
        rw [Nat.mul_add, Nat.mul_left_comm, counts, Nat.mul_comm a, Nat.mul_assoc]
      _ ≤ _ := Nat.add_le_add cut rem
  have exactSum : 2*A x s = E x + x + s*s :=
    hyperbola (Nat.sqrt_le x) (Nat.lt_succ_sqrt x)
  have slope : E x + s*s ≤ s*x := by
    have := short_sum x s
    rw [Nat.succ_mul s x] at this
    omega
  have upper := Nat.mul_le_mul_right (E y*(a-1)) slope
  have lower := Nat.mul_le_mul_left (E x) (harmonic_estimate y x s)
  have gap := Nat.mul_le_mul_left (E x+s*s) shift
  have scaled := congrArg (fun z => z*(y+1)*E x) exactSum
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < x) hs)
  grind

/-- A collision at a row of index at most seven cannot have an edge ratio
of four thirds or more from cutoff 961 onward. -/
theorem scale_lt_four_thirds {x y a : Nat} (hx : 961 ≤ x) (lt : x < y) (ha : 0 < a)
    (small : a ≤ 7) (eq : roots a x = roots a y) : 3*E y < 4*E x := by
  have hs := sqrt_bound (m := 31) hx
  have bound := scale_bound (by omega : 1 < x) lt ha eq
  have pos := E_strict (by omega : 0 < x) lt
  have h1 := Nat.mul_le_mul_left (E y) (by omega : a-1 ≤ 6)
  have h2 := Nat.mul_le_mul_left (E y) hs
  by_cases h : 4*E x ≤ 3*E y
  · have h3 := Nat.mul_le_mul_right x.sqrt h
    rw [Nat.mul_assoc, Nat.mul_assoc] at h3
    omega
  · omega

/-- An integer difference bounded by four cannot rescale by a factor
strictly between one and four thirds unless it vanishes. -/
private theorem short_gap {u v i j : Nat} (lt : v < u) (small : 3*u < 4*v)
    (bound : j ≤ 4) (scale : i*u = j*v) : i = 0 ∧ j = 0 := by
  by_cases zero : i = 0
  · rw [zero, Nat.zero_mul] at scale
    have := Nat.mul_eq_zero.mp scale.symm
    omega
  · have h := Nat.mul_lt_mul_of_pos_left lt (Nat.pos_of_ne_zero zero)
    rw [scale] at h
    have less := Nat.lt_of_mul_lt_mul_right h
    have cmp := Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero zero)
    rw [Nat.mul_assoc, Nat.mul_comm u, scale, ← Nat.mul_assoc,
      Nat.mul_assoc 4, Nat.mul_comm v, ← Nat.mul_assoc 4] at cmp
    have := Nat.lt_of_mul_lt_mul_right cmp
    omega

/-- Two colliding rows must start their tied blocks at the same point
at each cutoff. The common remainder can differ between cutoffs. -/
theorem aligned_remainders {x y a b : Nat} (hx : 961 ≤ x) (lt : x < y)
    (ha : 0 < a) (sa : a ≤ 7) (hb : 0 < b) (sb : b ≤ 9)
    (ea : roots a x = roots a y) (eb : roots b x = roots b y) :
    x%a = x%b ∧ y%a = y%b := by
  have grow := E_strict (by omega : 0 < x) lt
  have bound := scale_lt_four_thirds hx lt ha sa ea
  let k := fun n w => n*(w/n/2)
  have row (n : Nat) (eq : roots n x = roots n y) :
      2*k n x + x%n = x ∧ 2*k n y + y%n = y ∧ k n x*E y = k n y*E x := by
    obtain ⟨p,q,mass⟩ := (collision_iff (by omega : 1 < x) lt n).mp eq
    unfold k
    rw [Nat.mul_left_comm 2 n, Nat.mul_left_comm 2 n, show 2*(x/n/2) = x/n by omega,
      show 2*(y/n/2) = y/n by omega, Nat.div_add_mod, Nat.div_add_mod, Nat.mul_assoc,
      mass, Nat.mul_assoc]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨ax,ay,ma⟩ := row a ea
  obtain ⟨bx,by',mb⟩ := row b eb
  have := Nat.mod_lt y ha
  have := Nat.mod_lt y hb
  have h := short_gap grow bound (by omega : k a y - k b y ≤ 4)
    (i := k a x - k b x) (by rw [Nat.sub_mul, Nat.sub_mul, ma, mb])
  have g := short_gap grow bound (by omega : k b y - k a y ≤ 4)
    (i := k b x - k a x) (by rw [Nat.sub_mul, Nat.sub_mul, ma, mb])
  omega

/-- At the finitely many smaller cutoffs a strip estimate with ten
terms bounds the second cutoff, before the kernel checks integer ratios. -/
private theorem small_ratio {x y : Nat} (hx : 9 ≤ x) (small : x < 121) (lt : x < y)
    (eq : roots 3 x = roots 3 y) : 2*(y/6) < 3*(x/6) := by
  obtain ⟨p,q,mass⟩ := (collision_iff (by omega : 1 < x) lt 3).mp eq
  have first : ∀ i : Fin 121, 9 ≤ i.val → i.val/3%2 = 0 →
      E i.val ≤ 25*(i.val/6) := by decide +kernel
  have ey : E y ≤ 25*(y/3/2) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x/3/2)
    calc
      _ = y/3/2*E x := mass
      _ ≤ y/3/2*(25*(x/6)) := Nat.mul_le_mul_left _ (first ⟨x,small⟩ hx p)
      _ = _ := by rw [Nat.div_div_eq_div_mul x 3 2, Nat.mul_left_comm, Nat.mul_comm (y/3/2),
        Nat.mul_left_comm]
  have lower := harmonic_estimate y 2520 10
  rw [show A 2520 10 = 7381 by decide +kernel] at lower
  have sy : y < 166 := by omega
  have tab : ∀ i : Fin 121, 9 ≤ i.val → i.val/3%2 = 0 →
      ∀ j : Fin 166, j.val/3%2 = 0 → 3*(i.val/6) ≤ 2*(j.val/6) →
      i.val/3/2 * E j.val ≠ j.val/3/2 * E i.val := by decide +kernel
  exact Nat.lt_of_not_ge fun ge => tab ⟨x,small⟩ hx p ⟨y,sy⟩ q ge mass

/-- In a repeated row-three reading the tied counts have ratio below
three halves. Above the finite range this follows from the scale bound. -/
theorem row_three_ratio {x y : Nat} (hx : 9 ≤ x) (lt : x < y)
    (eq : roots 3 x = roots 3 y) : 2*(y/6) < 3*(x/6) := by
  by_cases small : x < 121
  · exact small_ratio hx small lt eq
  have mass := ((collision_iff (by omega : 1 < x) lt 3).mp eq).2.2
  have bound := scale_bound (by omega : 1 < x) lt (by decide) eq
  have pos := E_strict (by omega : 0 < x) lt
  have hs := sqrt_bound (m := 11) (by omega : 121 ≤ x)
  have ratio : 2*E y < 3*E x := by
    by_cases h : 3*E x ≤ 2*E y
    · have h1 := Nat.mul_le_mul_left (E y) hs
      have h2 := Nat.mul_le_mul_right x.sqrt h
      rw [Nat.mul_assoc, Nat.mul_assoc] at h2
      omega
    · omega
  have cmp := Nat.mul_lt_mul_of_pos_left ratio (by omega : 0 < x/3/2)
  rw [Nat.mul_left_comm, mass, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ 3] at cmp
  have := Nat.lt_of_mul_lt_mul_right cmp
  omega

/-- The simpler one-origin query also fits. -/
theorem row_three_diameter {x y : Nat} (hx : 9 ≤ x) (lt : x < y)
    (eq : roots 3 x = roots 3 y) : y < 2*(6*(x/6)-1) := by
  have q := ((collision_iff (by omega : 1 < x) lt 3).mp eq).2.1
  have := row_three_ratio hx lt eq
  omega

/-- Largest odd arrival at most three times the lower tied count. -/
def followup (x : Nat) : Nat := 3*(x/6) - ((x/6+1)%2)

/-- Any tied lower witness supplies one live odd row with exactly two
eligible origins throughout the remaining fiber. -/
theorem followup_count {x y : Nat} (hx : 9 ≤ x) (tie : x/3%2 = 0) (le : x ≤ y)
    (eq : roots 3 x = roots 3 y) :
    3 ≤ followup x ∧ followup x % 2 = 1 ∧ y / followup x = 2 := by
  have high : y < 3*followup x := by
    unfold followup
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · omega
    · have q := ((collision_iff (by omega : 1 < x) lt 3).mp eq).2.1
      have := row_three_ratio hx lt eq
      omega
  have pos : 0 < followup x := by unfold followup; omega
  have low := (Nat.le_div_iff_mul_le pos).mpr (show 2*followup x ≤ y by unfold followup; omega)
  have upper := (Nat.div_lt_iff_lt_mul pos).mpr high
  exact ⟨by unfold followup; omega, by unfold followup; omega, by omega⟩

/-- With the lower witness fixed, the second tied reading is injective. -/
theorem row_three_tied_followup {x y z : Nat} (hx : 9 ≤ x) (tie : x/3%2 = 0)
    (hy : x ≤ y) (hz : x ≤ z) (ey : roots 3 x = roots 3 y) (ez : roots 3 x = roots 3 z)
    (same : roots (followup x) y = roots (followup x) z) : y = z := by
  have cy := (followup_count hx tie hy ey).2.2
  have cz := (followup_count hx tie hz ez).2.2
  rcases Nat.lt_trichotomy y z with lt | eq | gt
  · have h := ((collision_iff (by omega : 1 < y) lt _).mp same).2.2
    have := E_strict (by omega : 0 < y) lt
    rw [cy, cz, show 2/2 = 1 by decide, Nat.one_mul, Nat.one_mul] at h
    omega
  · exact eq
  · have h := ((collision_iff (by omega : 1 < z) gt _).mp same.symm).2.2
    have := E_strict (by omega : 0 < z) gt
    rw [cy, cz, show 2/2 = 1 by decide, Nat.one_mul, Nat.one_mul] at h
    omega

/-- Two 417-term sums certify the full edge counts in the original model. -/
theorem edge_counts : E 174097 = 1953744 ∧ E 174151 = 1954350 := by
  have a := hyperbola (N := 174097) (m := 417) (by decide) (by decide)
  have b := hyperbola (N := 174151) (m := 417) (by decide) (by decide)
  rw [show A 174097 417 = 1150865 by decide +kernel] at a
  rw [show A 174151 417 = 1151195 by decide +kernel] at b
  omega

theorem collision_3_9 :
    roots 3 174097 = (3/404, 3/404) ∧ roots 3 174151 = (3/404, 3/404) ∧
    roots 9 174097 = (1/404, 1/404) ∧ roots 9 174151 = (1/404, 1/404) := by
  unfold roots
  rw [edge_counts.1, edge_counts.2]
  decide +kernel

end LatticeFiltration.RootCollisions
