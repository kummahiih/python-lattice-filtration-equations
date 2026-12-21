import LatticeFiltration.Sieve.Lines
import LatticeFiltration.Sieve.Cubic
import LatticeFiltration.Sieve.Repunit

/-!
Named statements for the article. Each entry has a stable, fully qualified
name at the top level, the precise hypotheses and a proof term from the
corresponding module. The key on the preceding line identifies the passage
in the article. These names refer to results proved in the imported modules.
-/

-- coefficient-parity
open Sieve.Lines Sieve RootTower in
theorem sieve_coefficient_parity (r a b c : Nat) (hr : 0 < r) :
    (∀ t, sample r a b c t % 2 = 1) ↔
      c % 2 = 1 ∧ JumpSpan [(a : Int)] (b : Int) :=
  Sieve.Lines.parity_lattice r a b c hr

-- prefix-axis
open Sieve.Lines Sieve RootTower in
theorem sieve_prefix_axis (N n d : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    Walker.allOnes d N n ↔ axis d (N/n+1) :=
  Sieve.Lines.prefix_axis N n d hn ho

-- first-axis
open Sieve.Lines Sieve RootTower in
theorem sieve_first_axis (L : Nat → Nat) (N n d : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    Walker.rootRun L d N n ↔ first d (N/n+1) :=
  Sieve.Lines.complete_axis L N n d hn ho hL

-- mersenne-run
open Sieve.Walker Sieve.MeanSquare in
theorem sieve_mersenne_run (L : Nat → Nat) (d N n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    rootRun L d N n ↔ N / n = 2^d - 1 :=
  Sieve.Walker.probability_run_iff L d N n hn ho hL

-- prefix-lift
open Sieve.Polynomial Sieve.Walker in
theorem sieve_prefix_lift (c t d n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) (hd : 1 ≤ d)
    (h : allOnes d (n * row c t) n) :
    allOnes (d+1) (n * row c (t+2^d)) n ↔ ¬ allOnes (d+1) (n * row c t) n :=
  Sieve.Polynomial.prefix_lift c t d n hn ho hd h

-- quadratic-residue
open Sieve.Lines Sieve RootTower in
theorem sieve_quadratic_residue (c d p n : Nat) (hc : c % 2 = 1) (hd : 1 ≤ d)
    (hp : p < 2) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ t, t < 2^d ∧ t % 2 = p ∧ Walker.allOnes d (n * Polynomial.row c t) n ∧
      ∀ u, u < 2^d → u % 2 = p → Walker.allOnes d (n * Polynomial.row c u) n → u = t :=
  Sieve.Lines.two_residues c d p n hc hd hp hn ho

-- euler-obstruction
open Sieve.Polynomial Sieve.Walker in
theorem sieve_euler_obstruction (t d : Nat) : row 41 t + 1 ≠ 2^d :=
  Sieve.Polynomial.euler_not_power t d

-- euler-live
open Sieve.Polynomial Sieve.Walker in
theorem sieve_euler_live (L : Nat → Nat) (d p n : Nat) (hd : 1 ≤ d) (hp : p < 2)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    ∃ t, t < 2^d ∧ t % 2 = p ∧
      (∀ j, j < d → rootOne ((n * row 41 t)/2^j) n (L ((n * row 41 t)/2^j))) ∧
      n ≤ (n * row 41 t)/2^d ∧ (∀ k, ¬ rootRun L k (n * row 41 t) n) :=
  Sieve.Polynomial.euler_live_prefix L d p n hd hp hn ho hL

-- square-reduction
open Sieve.Repunit Sieve in
theorem sieve_square_reduction (t d : Nat) :
    t*t + t + 1 = 2^d - 1 ↔ (2*t+1)^2 + 7 = 2^(d+2) :=
  Sieve.Repunit.square_iff t d

-- nagell-list
open Sieve.Nagell in
theorem sieve_nagell_list (x n : Nat) (he : x^2 + 7 = 2^n) :
    (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
    (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15) :=
  Sieve.Nagell.ramanujan_nagell x n he

-- quadratic-runs
open Sieve.Repunit Sieve in
theorem sieve_quadratic_runs (L : Nat → Nat) (t d n s : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hs : s < n) (hL : ∀ M, n ≤ M → 0 < L M) :
    Walker.rootRun L d (n * value t + s) n ↔ Listed t d :=
  Sieve.Repunit.all_runs L t d n s hn ho hs hL

-- quadratic-primes
open Sieve.Repunit Sieve in
theorem sieve_quadratic_primes (t d : Nat) :
    (Prime (value t) ∧ value t = 2^d - 1) ↔ PrimeListed t d :=
  Sieve.Repunit.all_primes t d

-- cubic-runs
open Sieve.Cubic Sieve.Walker in
theorem sieve_cubic_runs (L : Nat → Nat) (t d n : Nat)
    (hn : 3 ≤ n) (ho : n % 2 = 1) (hL : ∀ M, n ≤ M → 0 < L M) :
    rootRun L d (n * row t) n ↔
      (t = 0 ∧ d = 1) ∨ (t = 1 ∧ d = 2) ∨ (t = 3 ∧ d = 5) :=
  Sieve.Cubic.probability_iff L t d n hn ho hL

-- interval-gates
open Sieve.Circuit Sieve.Walsh Sieve.Preparation Sieve.Complement in
theorem sieve_interval_gates (m : Nat) (hm : 0 < m) :
    ∃ (l : Nat) (ls : List Nat), (l :: ls).Pairwise (· < ·) ∧
      weight (l :: ls) = m ∧ prepare l ls = block 0 m (pos 1 1) :=
  Sieve.Circuit.arbitrary_length m hm

-- same-state
open Sieve.Circuit Sieve.Walsh Sieve.Preparation Sieve.Complement in
theorem sieve_same_state (d : Nat) (hd : 0 < d) :
    ∃ f : Word → Int, mass d f = ((2^d - 1 : Nat) : Int) ∧ 0 < mass d f ∧
      (∀ x : Word, x.length = d →
        (walkerGates d x = [] ∧ f x = 0 ∨ walkerGates d x = pos 1 1 ∧ f x = 1)) ∧
      ∀ x y : Word, x.length = d → y.length = d →
        density d f x y = density d (branch d true) x y ∧
        density d f x y =
          if x = zeroWord d ∨ y = zeroWord d then 0 else 1 / ((2^d-1 : Nat) : Rat) :=
  Sieve.Circuit.gate_density d hd

-- complement-iff
open Sieve.Complement Sieve.Walsh Sieve.Preparation in
theorem sieve_complement_iff (d m : Nat) (hp : 0 < m) (hm : m < 2^d) :
    (∀ x : Word, x.length = d → allX (interval m) x =
      if 1 ≤ value x ∧ value x ≤ m then 1 else 0) ↔ m = 2^d - 1 :=
  Sieve.Complement.exact_length_iff d m hp hm

-- four-terms
open Sieve.Lines Sieve RootTower in
theorem sieve_four_terms (t : Nat) :
    t^3+t^2+t+1 = (t+1)*(t^2+1) :=
  Sieve.Lines.four_terms t

-- root-excess
open Sieve.Walker Sieve.MeanSquare in
theorem sieve_root_excess (r d L : Nat) (hL : 0 < L) (hr : d ≤ r) (x y : Rat)
    (hx : isRoot (pairProbability (r*r) L) x)
    (hy : isRoot (pairProbability (d*d) L) y) :
    (L : Rat) * (x-y) = ((r-d : Nat) : Rat) :=
  Sieve.Walker.recover_excess r d L hL hr x y hx hy

-- row-bit
open Sieve.MeanSquare in
theorem sieve_row_bit (N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) : bit N n = N/n % 2 :=
  Sieve.MeanSquare.bit_eq N n hn ho

-- ones-prefix
open Sieve.Walker Sieve.MeanSquare in
theorem sieve_ones_prefix (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    allOnes d N n ↔ 2^d ∣ N/n + 1 :=
  Sieve.Walker.all_ones_iff d N n hn ho

-- reverse-count
open Sieve.Walker Sieve.MeanSquare in
theorem sieve_reverse_count (d N n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (h : completeRun d N n) :
    readBits d N n = rebuild d ∧ rebuild d = N/n :=
  Sieve.Walker.reconstruct d N n hn ho h

-- binary-reset
open Sieve.RootTower in
theorem sieve_binary_reset (m d : Nat) :
    weightedJump m d = if 2^d ∣ m+1 then 1 - (2 : Int)^d else 1 :=
  Sieve.RootTower.weightedJump_reset m d

-- integer-span
open Sieve.RootTower in
theorem sieve_integer_span (xs : List Int) (b : Int) :
    JumpSpan xs b ↔ (2 : Int)^xs.length ∣ weighted xs + b :=
  Sieve.RootTower.jump_span_iff xs b

-- period-mean
open Sieve.RootTower in
theorem sieve_period_mean (xs : List Int) (b : Int) :
    JumpSpan xs b ↔ (2 : Int)^xs.length ∣ cofactorSum xs b (2^xs.length) :=
  Sieve.RootTower.integral_period_mean_iff xs b

-- last-class
open Sieve.RootTower in
theorem sieve_last_class (d : Nat) (t : Int) :
    JumpSpan (List.replicate d 0) t ↔ (2 : Int)^d ∣ t :=
  Sieve.RootTower.final_indicator_iff d t

-- project-pair
open Sieve.RootTower in
theorem sieve_project_pair (w r a b z : Int) (hz : a + b = 2 * z) :
    (w + r) * energy w r a b = (w*a - r*b)^2 + 4*w*r*z^2 :=
  Sieve.RootTower.schur_identity w r a b z hz

-- parity-plane
open Sieve.RootTower in
theorem sieve_parity_plane (w r : Int) (hr : 0 < r) (hw : r ≤ w) :
    (∀ a b : Int, admissible 2 a b → (a ≠ 0 ∨ b ≠ 0) →
      w * (r * 2^2) ≤ (energy w r a b)^2) ↔ w ≤ 4*r :=
  Sieve.RootTower.parity_test_iff w r hr hw

-- refinement-gain
open Sieve.RootTower in
theorem sieve_refinement_gain (w : Rat) (xs : List Rat) (a b : Rat)
    (ha : 0 < a) (hb : 0 < b) :
    4^(xs.length + 1) * a * b * (a+b) *
      (pairRatio w (xs ++ [a]) b - pairRatio w xs (a+b)) = w * (a-b)^2 :=
  Sieve.RootTower.refinement_difference w xs a b ha hb

-- refinement-order
open Sieve.RootTower in
theorem sieve_refinement_order (w : Rat) (xs : List Rat) (a b : Rat)
    (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    pairRatio w xs (a+b) ≤ pairRatio w (xs ++ [a]) b ∧
    (pairRatio w xs (a+b) = pairRatio w (xs ++ [a]) b ↔ a = b) :=
  Sieve.RootTower.refinement_order w xs a b hw ha hb

-- origin-labels
open Sieve.Walsh in
theorem sieve_origin_labels (N n d i : Nat) (hn : 3 ≤ n) (hd : 0 < d)
    (count : N / n = 2^d - 1) :
    eligible N n i ↔
      ∃ x ∈ (labels d).erase (zeroWord d), origin n (value x) = i ∧
        ∀ y ∈ (labels d).erase (zeroWord d), origin n (value y) = i → y = x :=
  Sieve.Walsh.origin_bijection N n d i hn hd count

-- flag-success
open Sieve.Preparation Sieve.Walsh in
theorem sieve_flag_success (d : Nat) :
    probability d true = ((2^d - 1 : Nat) : Rat) / (2 : Rat)^d :=
  Sieve.Preparation.success d

-- flag-state
open Sieve.Preparation Sieve.Walsh in
theorem sieve_flag_state (d : Nat) (hd : 0 < d) :
    0 < mass d (branch d true) ∧
    ∀ x y : Word, x.length = d → y.length = d →
      density d (branch d true) x y =
      if x = zeroWord d ∨ y = zeroWord d then 0 else 1 / ((2^d-1 : Nat) : Rat) :=
  Sieve.Preparation.conditional_state d hd

-- observed-origins
open Sieve.Walker Sieve.MeanSquare in
theorem sieve_observed_origins (d N n i : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hd : 0 < d) (h : completeRun d N n) :
    Sieve.Walsh.eligible N n i ↔
      ∃ x : Sieve.Walsh.Word, (x.length = d ∧ Sieve.Circuit.walkerGates d x = Sieve.Circuit.pos 1 1) ∧
        Sieve.Walsh.origin n (Sieve.Walsh.value x) = i ∧
        ∀ y : Sieve.Walsh.Word, (y.length = d ∧ Sieve.Circuit.walkerGates d y = Sieve.Circuit.pos 1 1) →
          Sieve.Walsh.origin n (Sieve.Walsh.value y) = i → y = x :=
  Sieve.Walker.observed_gate_origins d N n i hn ho hd h

-- walsh-readout
open Sieve.Preparation Sieve.Walsh in
theorem sieve_walsh_readout (s : Word) (hd : 0 < s.length) :
    givenSuccess s = if s = zeroWord s.length then
      ((2^s.length - 1 : Nat) : Rat) / (2 : Rat)^s.length
    else 1 / ((2 : Rat)^s.length * ((2^s.length - 1 : Nat) : Rat)) :=
  Sieve.Preparation.conditional_readout s hd

-- sieve-sign
open Sieve.Preparation Sieve.Walsh in
theorem sieve_sign (N n d : Nat) (hn : 3 ≤ n) (odd : n % 2 = 1)
    (count : N / n = 2^(d+1) - 1) :
    let row := ((labels (d+1)).erase (zeroWord (d+1))).map (fun x => origin n (value x))
    let D : Int := (row.filter (fun i => i % 2 == 0)).length
    let R : Int := (row.filter (fun i => i % 2 == 1)).length
    row.Nodup ∧ (∀ i, i ∈ row ↔ eligible N n i) ∧
      had (d+1) (branch (d+1) true) (true :: zeroWord d) = D - R ∧ D - R = -1 :=
  Sieve.Preparation.parity_readout N n d hn odd count
