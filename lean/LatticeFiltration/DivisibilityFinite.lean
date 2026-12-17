import Std

/-! A finite two-component approximation to the actual ordered arc counts,
    with an explicit dyadic error for every cutoff and event.
    All divisions below are natural number quotients. -/
namespace DivisibilityWalk.Finite

/-- Sum over positive integers up to the endpoint, inclusive. -/
def S : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => S n f + f (n+1)

theorem mono (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, 0 < i → i ≤ n → f i ≤ g i) : S n f ≤ S n g := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    simp only [S]
    exact Nat.add_le_add (ih (fun i hi hn => h i hi (by omega)))
      (h (n+1) (by omega) (by omega))

theorem split (n : Nat) (f g : Nat → Nat) :
    S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; omega

theorem scale (n a : Nat) (f : Nat → Nat) :
    S n (fun i => a * f i) = a * S n f := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Nat.mul_add]

theorem flip (n m : Nat) (f : Nat → Nat → Nat) :
    S n (fun i => S m (f i)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [S]
    induction m with
    | zero => simp [S]
    | succ m ih => rw [S, Nat.add_zero]; exact ih
  | succ n ih => simp only [S, split, ih]

def mark (i j : Nat) : Nat := if i = j then 1 else 0

private theorem marks (n j : Nat) :
    S n (fun i => mark i j) = if 0 < j ∧ j ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [S]; omega
  | succ n ih => rw [S, ih, mark]; grind

private theorem allOnes (n : Nat) : S n (fun _ => 1) = n := by
  induction n <;> simp_all [S]

def hit (i j : Nat) : Nat := if i ∣ j then 1 else 0
def tau (N n : Nat) := S N (fun i => hit i n)
def deg (N n : Nat) := N / n + tau N n - 2
def mass (N x : Nat) := S N (fun i => x / i)

theorem row (N i : Nat) : S N (hit i) = N / i := by
  induction N with
  | zero => simp [S]
  | succ n ih => rw [S, ih, Nat.succ_div]; rfl

/-- Unweighted undirected edges, with no loops. -/
def adj (i j : Nat) : Nat :=
  if i ≠ j ∧ (i ∣ j ∨ j ∣ i) then 1 else 0

private theorem incidence (i j : Nat) :
    hit i j + hit j i = adj i j + 2 * mark j i := by
  by_cases eq : i = j
  · simp [eq, hit, adj, mark]
  have h : ¬ (i ∣ j ∧ j ∣ i) := fun h => eq (Nat.dvd_antisymm h.1 h.2)
  unfold hit adj mark
  grind

/-- Count actual neighbors in the graph. -/
theorem degree_formula {n N : Nat} (hn : 0 < n) (hN : n ≤ N) :
    S N (adj n) = deg N n := by
  have eq : (fun j => hit n j + hit j n) = (fun j => adj n j + 2 * mark j n) :=
    funext (incidence n)
  have he := congrArg (S N) eq
  rw [split, row, split, scale, marks, ite_eq_left ⟨hn, hN⟩] at he
  unfold deg tau
  omega

def pairs (N i : Nat) :=
  S N (fun j => S N (fun k => adj i j * adj i k))

/-- Count ordered pairs of oriented edges with the same tail.
    The two edges may be identical, as the walkers are independent. -/
theorem pairs_square {N i : Nat} (hi : 0 < i) (hi' : i ≤ N) :
    pairs N i = (deg N i)^2 := by
  have he : (fun j => S N (fun k => adj i j * adj i k)) =
      (fun j => S N (adj i) * adj i j) := by
    funext j
    rw [scale, Nat.mul_comm]
  unfold pairs
  rw [he, scale, degree_formula hi hi', Nat.pow_two]

def gap (x y : Nat) := (x-y) + (y-x)

theorem floor_bounds {i : Nat} (N : Nat) (hi : 0 < i) :
    (N/i)^2 ≤ N^2/i^2 ∧ N^2/i^2 ≤ (N/i)^2 + 2*(N/i) := by
  have isq : 0 < i^2 := by rw [Nat.pow_two]; exact Nat.mul_pos hi hi
  constructor
  · apply (Nat.le_div_iff_mul_le isq).mpr
    have h := Nat.pow_le_pow_left (Nat.div_mul_le_self N i) 2
    rwa [Nat.mul_pow] at h
  · have h := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ N hi) (show 2 ≠ 0 by decide)
    rw [Nat.mul_comm i, Nat.mul_pow] at h
    have := (Nat.div_lt_iff_lt_mul isq).mpr h
    have e : (N/i+1)^2 = (N/i)^2 + 2*(N/i) + 1 := by grind
    omega


def approxCount (N i : Nat) := N^2 / i^2 + (tau N i)^2
def triples (N : Nat) := S N (fun i => (N/i) * tau N i)

private theorem tau_unit (N : Nat) : tau (N+1) 1 = 1 := by
  have he : (fun i => hit i 1) = (fun i => mark i 1) := by
    funext i
    simp [hit, mark]
  rw [tau, he, marks, ite_eq_left (by omega)]

private theorem tau_ge_two {n N : Nat} (hn : 1 < n) (hN : n ≤ N) : 2 ≤ tau N n := by
  have h := mono N (fun i => mark i 1 + mark i n) (fun i => hit i n) (by
    intro i _ _
    by_cases h : i = n
    · simp [mark, hit, h, show n ≠ 1 by omega]
    by_cases g : i = 1
    · simp [mark, hit, g, show 1 ≠ n by omega]
    simp [mark, h, g])
  rw [split, marks, marks, ite_eq_left (by omega), ite_eq_left (by omega)] at h
  exact h

private theorem local_bound {a t d f : Nat} (ha : 1 ≤ a) (ht : 2 ≤ t)
    (hd : d = a+t-2) (lo : a^2 ≤ f) (hi : f ≤ a^2 + 2*a) :
    gap (d^2) (f + t^2) ≤ 2*(a*t)+2 := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le ht
  have e : d^2 + 4*a + 4*t = a^2 + t^2 + 2*(a*t) + 4 := by
    have h : d+2 = a+t := by omega
    have h' := congrArg (fun z : Nat => z*z) h
    grind
  have aux : 6*a+4*t ≤ 4*(a*t)+6 := by
    have e' : 4*(a*t)+6 = 6*a+4*t + 2*x + 4*x*y := by
      rw [hx, hy]
      grind
    omega
  unfold gap
  omega

/-- A pointwise estimate, including the exceptional vertex 1. -/
theorem pointwise {i N : Nat} (hi : 0 < i) (hin : i ≤ N) :
    gap (pairs N i) (approxCount N i) ≤ 2*((N/i) * tau N i)+2 := by
  rw [pairs_square hi hin, approxCount]
  by_cases hu : i = 1
  · subst i
    cases N with
    | zero => omega
    | succ n =>
      simp only [deg, tau_unit, Nat.div_one, Nat.one_pow]
      have h : n+1+1-2 = n := by omega
      rw [h, Nat.mul_one]
      have e : (n+1)^2 = n^2 + 2*n + 1 := by grind
      unfold gap
      omega
  · have f := floor_bounds N hi
    exact local_bound (Nat.div_pos hin hi) (tau_ge_two (by omega) hin) rfl f.1 f.2

/-- All absolute errors are summed before cancellation. -/
theorem two_components (N : Nat) :
    S N (fun i => gap (pairs N i) (approxCount N i)) ≤ 2*triples N + 2*N := by
  calc
    _ ≤ S N (fun i => 2*((N/i)*tau N i) + 2*1) := by
      apply mono
      intro i hi hin
      exact pointwise hi hin
    _ = _ := by rw [split, scale, scale, allOnes, triples]


private theorem sum_prefix (m n : Nat) (f : Nat → Nat) (h : m ≤ n) : S m f ≤ S n f := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases h' : m = n+1
    · exact Nat.le_of_eq (congrArg (fun z => S z f) h')
    rw [S]
    have := ih (by omega)
    omega

private theorem next_block (x b j : Nat) (hb : 0 < b) :
    mass (b+j) x ≤ mass b x + j*(x/b) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, mass, S, Nat.succ_mul]
    have h := Nat.div_le_div_left (show b ≤ b+j+1 by omega) (show 0 < b by omega) (a := x)
    unfold mass at ih ⊢
    omega

/-- Elementary dyadic bound on the sum of the floor quotients. -/
theorem mass_bound {N k : Nat} (x : Nat) (h : N ≤ 2^k) :
    mass N x ≤ (k+1)*x := by
  have aux : ∀ j, mass (2^j) x ≤ (j+1)*x := by
    intro j
    induction j with
    | zero => simp [mass, S]
    | succ j ih =>
      have block := next_block x (2^j) (2^j) (by exact Nat.pow_pos (by decide))
      have := Nat.mul_div_le x (2^j)
      rw [Nat.pow_succ, Nat.mul_two, Nat.succ_mul]
      omega
  exact Nat.le_trans (sum_prefix N (2^k) (fun i => x/i) h) (aux k)

/-- Discrete summation by parts for nonnegative decreasing weights. -/
private theorem abel (n c : Nat) (f g : Nat → Nat)
    (bounds : ∀ j, S j f ≤ c*j)
    (decr : ∀ i, 0 < i → g (i+1) ≤ g i) (t : Nat) (ht : n ≠ 0 → t ≤ g n) :
    S n (fun i => f i*g i) + (c*n)*t ≤ c*S n g + S n f*t := by
  induction n generalizing t with
  | zero => simp [S]
  | succ n ih =>
    have step := ih (g (n+1)) (fun ne => decr n (by omega))
    have ht' := ht (by omega)
    have h := Nat.mul_le_mul_right (g (n+1)-t) (bounds (n+1))
    rw [Nat.mul_sub, Nat.mul_sub] at h
    have le2 := Nat.mul_le_mul_left (c*(n+1)) ht'
    have le := Nat.mul_le_mul_left (S (n+1) f) ht'
    rw [S, S, S]
    rw [S] at h le
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at h le le2 ⊢
    omega

theorem triple_bound {N k : Nat} (h : N ≤ 2^k) :
    triples N ≤ (k+1)^2 * N := by
  have b : ∀ j, S j (tau N) ≤ (k+1)*j := by
    intro j
    unfold tau
    rw [← flip N j hit]
    simp only [row]
    exact mass_bound j h
  have d : ∀ i, 0 < i → N/(i+1) ≤ N/i := by
    intro i hi
    exact Nat.div_le_div_left (by omega) hi
  have ha := abel N (k+1) (tau N) (fun i => N/i) b d 0 (by simp)
  simp only [Nat.mul_zero, Nat.add_zero] at ha
  have hb := Nat.mul_le_mul_left (k+1) (mass_bound N h)
  rw [Nat.pow_two, Nat.mul_assoc]
  unfold triples
  simp only [Nat.mul_comm (N / _) (tau N _)]
  exact Nat.le_trans ha hb


/-- Explicit bound independent of any asymptotic estimate. -/
def budget (N k : Nat) := 2*((k+1)^2*N)+2*N

theorem finite_l1 {N k : Nat} (h : N ≤ 2^k) :
    S N (fun i => gap (pairs N i) (approxCount N i)) ≤ budget N k :=
  Nat.le_trans (two_components N)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (triple_bound h)) (2*N))

/-- The selected weight of an arbitrary event on labels 1,...,N. -/
def event (N : Nat) (w : Nat → Nat) (I : Nat → Bool) :=
  S N (fun i => if I i then w i else 0)

private theorem transport (N : Nat) (w v : Nat → Nat) (I : Nat → Bool) :
    event N w I ≤ event N v I + S N (fun i => w i-v i) ∧
    S N w ≤ S N v + S N (fun i => w i-v i) := by
  unfold event
  rw [← split, ← split]
  constructor
  · apply mono
    intro i _ _
    split <;> omega
  · apply mono
    intro i _ _
    omega

private theorem normalized (a b W V p q : Nat)
    (hb : b ≤ V) (hu : a ≤ b+p) (hl : b ≤ a+q)
    (hw : W ≤ V+p) (hv : V ≤ W+q) :
    gap (V*a) (W*b) ≤ V*(p+q) := by
  have t1 := Nat.mul_le_mul_left V hu
  have t2 := Nat.mul_le_mul_right b hv
  have t3 := Nat.mul_le_mul_right q hb
  have t4 := Nat.mul_le_mul_left V hl
  have t5 := Nat.mul_le_mul_right b hw
  have t6 := Nat.mul_le_mul_right p hb
  rw [Nat.add_mul, Nat.mul_comm q b] at t2
  rw [Nat.add_mul, Nat.mul_comm p b] at t5
  rw [Nat.mul_add] at t1 t4 ⊢
  unfold gap
  omega

/-- For every event the discrepancy of the two normalized weights is at most
    the L1 numerator error divided by the original total. Denominators cleared. -/
theorem event_bound (N : Nat) (w v : Nat → Nat) (I : Nat → Bool) :
    gap (S N v * event N w I) (S N w * event N v I) ≤
      S N v * S N (fun i => gap (w i) (v i)) := by
  have hb : event N v I ≤ S N v := by
    apply mono
    intro i _ _
    split <;> omega
  have h := transport N w v I
  have g := transport N v w I
  have e := normalized _ _ _ _ _ _ hb h.1 g.1 h.2 g.2
  rw [← split] at e
  exact e

/-- Main all-events inequality on ordered arc pairs, with no divisor estimates
    or hypotheses on the event. Here k is a dyadic cutoff exponent. -/
theorem finite_sieve {N k : Nat} (h : N ≤ 2^k) (I : Nat → Bool) :
    gap (S N (approxCount N) * event N (pairs N) I)
        (S N (pairs N) * event N (approxCount N) I) ≤
    S N (approxCount N) * budget N k :=
  Nat.le_trans (event_bound N (pairs N) (approxCount N) I)
    (Nat.mul_le_mul_left _ (finite_l1 h))

/-- Both denominators in the probability comparison are nonzero for N ≥ 2. -/
theorem totals {N : Nat} (h : 2 ≤ N) :
    0 < S N (pairs N) ∧ (N-1)^2 ≤ S N (pairs N) ∧
    N^2+1 ≤ S N (approxCount N) := by
  have p := sum_prefix 1 N (pairs N) (by omega)
  have q := sum_prefix 1 N (approxCount N) (by omega)
  have t : tau N 1 = 1 := by
    cases N with
    | zero => omega
    | succ n => exact tau_unit n
  rw [S, S, Nat.zero_add, pairs_square (by omega) (by omega), deg, t,
    Nat.div_one, show N+1-2 = N-1 by omega] at p
  rw [S, S, Nat.zero_add, approxCount, t, Nat.one_pow, Nat.div_one] at q
  exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) p, p, q⟩

private theorem collapse (N d k : Nat) (hd : d ≤ N) :
    S N (fun s => s^(k+1) * mark s d) = d^(k+1) := by
  have e : (fun s => s^(k+1)*mark s d) = (fun s => d^(k+1)*mark s d) := by
    funext s
    by_cases h : s = d <;> simp [h, mark]
  rw [e, scale, marks]
  by_cases h : d = 0
  · simp [h]
  · rw [ite_eq_left ⟨by omega, hd⟩, Nat.mul_one]

/-- Number of coordinates of degree s in the principal filter of m.
    In a degree filtration this is the increase of intersection rank. -/
def rankStep (N m s : Nat) :=
  S N (fun i => mark s (S N (adj i)) * hit m i)

/-- Compute the selected mass for k+1 walkers from the block increments.
    Zero-degree coordinates, if present, contribute nothing. -/
theorem rank_mass (N m k : Nat) :
    S N (fun s => s^(k+1) * rankStep N m s) =
    S N (fun i => (S N (adj i))^(k+1) * hit m i) := by
  let F (s i : Nat) := s^(k+1) * (mark s (S N (adj i)) * hit m i)
  have h : (fun s => s^(k+1)*rankStep N m s) = fun s => S N (F s) := by
    funext s
    unfold F rankStep
    rw [scale]
  rw [h, flip N N F]
  apply congrArg (S N)
  funext i
  have hd : S N (adj i) ≤ N := by
    have hb := mono N (adj i) (fun _ => 1) (by
      intro j _ _
      unfold adj
      split <;> omega)
    rw [allOnes] at hb
    exact hb
  have e : (fun s => F s i) = fun s => hit m i * (s^(k+1)*mark s (S N (adj i))) := by
    funext s
    unfold F
    rw [← Nat.mul_assoc, Nat.mul_comm]
  rw [e, scale, collapse N _ k hd, Nat.mul_comm]

end DivisibilityWalk.Finite
