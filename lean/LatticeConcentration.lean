import WeightedFlagCertificate
import ArithmeticGuards

/-! CXXIII–CXXVIII: finite concentration ledgers in integer-cleared units.
No real integrals, probability space, Voronoi tessellation or canonical
filtration solver are constructed in this module. -/

namespace LatticeConcentration

open OrthogonalComponents (sumTerms sumTerms_zero sumTerms_nonnegative)
open WeightedFlagCertificate (sum_add sum_smul square_nonnegative)

/-- The retained central volume numerator decreases with dimension
when its one-axis fraction has numerator a and denominator b. -/
theorem central_fraction_step (a b n : Nat) (h : a ≤ b) :
    a^(n+1)*b^n ≤ a^n*b^(n+1) := by
  rw [Nat.pow_succ a n, Nat.pow_succ b n]
  calc
    (a^n*a)*b^n = (a^n*b^n)*a := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ (a^n*b^n)*b := Nat.mul_le_mul (Nat.le_refl _) h
    _ = a^n*(b^n*b) := by simp only [Nat.mul_assoc]

/-- The nonnegative numerator of the complementary boundary fraction. -/
theorem central_boundary_complement (a b n : Nat) (h : a ≤ b) :
    a^n + (b^n-a^n) = b^n := by
  have hp := ArithmeticGuards.power_mono a b h n
  omega

def weightSum (xs : List Int) : Int := sumTerms id xs

def squareSum (xs : List Int) : Int :=
  sumTerms (fun a => a*a) xs

def axisCount (xs : List Int) : Int :=
  sumTerms (fun _ => 1) xs

theorem axis_count_length (xs : List Int) :
    axisCount xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 1 + axisCount xs = ((xs.length + 1 : Nat) : Int)
    rw [ih]
    simp
    omega

theorem weight_sum_nonnegative (xs : List Int)
    (h : ∀ a, a ∈ xs → 0 ≤ a) : 0 ≤ weightSum xs :=
  sumTerms_nonnegative _ _ h

theorem square_sum_nonnegative (xs : List Int) : 0 ≤ squareSum xs :=
  sumTerms_nonnegative _ _ (fun a _ => square_nonnegative a)

theorem square_sum_positive (a : Int) (xs : List Int)
    (h : 0 < a) : 0 < squareSum (a::xs) := by
  have hp := Int.mul_pos h h
  have hs := square_sum_nonnegative xs
  change 0 < a*a + squareSum xs
  omega

/-- The effective-rank numerator is at least its denominator for
nonnegative weights. -/
theorem effective_lower (xs : List Int) (h : ∀ a, a ∈ xs → 0 ≤ a) :
    squareSum xs ≤ weightSum xs * weightSum xs := by
  induction xs with
  | nil => simp [squareSum, weightSum, sumTerms]
  | cons a xs ih =>
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ b, b ∈ xs → 0 ≤ b :=
      fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    have hs := weight_sum_nonnegative xs ht
    have hc := Int.mul_nonneg ha hs
    have hi := ih ht
    change a*a + squareSum xs ≤
      (a + weightSum xs)*(a + weightSum xs)
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (weightSum xs) a]
    omega

/-- A row of pairwise squared differences expands into three sums. -/
theorem row_gap_formula (a : Int) (xs : List Int) :
    sumTerms (fun b => (a-b)*(a-b)) xs =
      axisCount xs*(a*a) - 2*a*weightSum xs + squareSum xs := by
  induction xs with
  | nil => simp [axisCount, weightSum, squareSum, sumTerms]
  | cons b xs ih =>
    change (a-b)*(a-b) + sumTerms (fun v => (a-v)*(a-v)) xs =
      (1+axisCount xs)*(a*a) - 2*a*(b+weightSum xs) +
        (b*b+squareSum xs)
    rw [ih]
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simp only [Int.mul_one, ← Int.mul_assoc]
    omega

def pairGap : List Int → Int
  | [] => 0
  | a::xs => sumTerms (fun b => (a-b)*(a-b)) xs + pairGap xs

theorem pair_gap_nonnegative (xs : List Int) : 0 ≤ pairGap xs := by
  induction xs with
  | nil => simp [pairGap]
  | cons a xs ih =>
    have hr := sumTerms_nonnegative (fun b => (a-b)*(a-b)) xs
      (fun b _ => square_nonnegative (a-b))
    change 0 ≤ sumTerms (fun b => (a-b)*(a-b)) xs + pairGap xs
    omega

/-- Lagrange's identity for a finite sequence. No Cauchy–Schwarz
inequality is assumed as a premise. -/
theorem pair_gap_identity (xs : List Int) :
    axisCount xs * squareSum xs - weightSum xs * weightSum xs =
      pairGap xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (1+axisCount xs)*(a*a+squareSum xs) -
      (a+weightSum xs)*(a+weightSum xs) =
      sumTerms (fun b => (a-b)*(a-b)) xs + pairGap xs
    rw [row_gap_formula, ← ih]
    simp only [Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simp only [Int.mul_one, ← Int.mul_assoc]
    omega

/-- Cross-multiplied Cauchy–Schwarz upper bound for effective rank. -/
theorem effective_upper (xs : List Int) :
    weightSum xs * weightSum xs ≤ (xs.length : Int) * squareSum xs := by
  have h := pair_gap_nonnegative xs
  rw [← pair_gap_identity, axis_count_length] at h
  omega

theorem effective_bounds (a : Int) (xs : List Int)
    (positive : 0 < a) (nonnegative : ∀ b, b ∈ a::xs → 0 ≤ b) :
    0 < squareSum (a::xs) ∧
      squareSum (a::xs) ≤ weightSum (a::xs)*weightSum (a::xs) ∧
      weightSum (a::xs)*weightSum (a::xs) ≤
        ((a::xs).length : Int)*squareSum (a::xs) :=
  ⟨square_sum_positive a xs positive, effective_lower _ nonnegative,
    effective_upper _⟩

theorem sum_append {I : Type} (f : I → Int) (xs ys : List I) :
    sumTerms f (xs ++ ys) = sumTerms f xs + sumTerms f ys := by
  induction xs with
  | nil => simp [sumTerms]
  | cons a xs ih =>
    simp only [List.cons_append, sumTerms, ih]
    omega

/-- Grouping supplied coordinate blocks preserves the finite sums.
The blocks must represent the original axes with multiplicity one
when interpreting this as a canonical-stage ledger. -/
theorem sum_blocks {I : Type} (f : I → Int) (blocks : List (List I)) :
    sumTerms f blocks.flatten = sumTerms (sumTerms f) blocks := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    change sumTerms f (block ++ rest.flatten) =
      sumTerms f block + sumTerms (sumTerms f) rest
    rw [sum_append, ih]

theorem stage_moment_ledgers (blocks : List (List Int)) :
    weightSum blocks.flatten = sumTerms weightSum blocks ∧
    squareSum blocks.flatten = sumTerms squareSum blocks := by
  exact ⟨sum_blocks id blocks, sum_blocks (fun a => a*a) blocks⟩

/-- Integer-cleared identity behind 144/180 = 4/5 in relative
variance. No analytic moment calculation is asserted. -/
theorem relative_variance_constants (s q : Int) :
    5*(144*q)*(s*s) = 4*(180*(s*s))*q := by
  calc
    5*(144*q)*(s*s) = (5*144)*(q*(s*s)) := by ac_rfl
    _ = (4*180)*(q*(s*s)) := by
      rw [show (5 : Int)*144 = 4*180 by decide]
    _ = 4*(180*(s*s))*q := by ac_rfl

/-- Finite weighted event bound, the arithmetic step of Chebyshev.
Weights and squared deviations are supplied in cleared integer units. -/
theorem finite_tail_bound {I : Type} (indices : List I)
    (mass deviationSq : I → Int) (thresholdSq : Int)
    (nonnegative : ∀ i, i ∈ indices → 0 ≤ mass i)
    (large : ∀ i, i ∈ indices → thresholdSq ≤ deviationSq i) :
    thresholdSq * sumTerms mass indices ≤
      sumTerms (fun i => mass i * deviationSq i) indices := by
  induction indices with
  | nil => simp [sumTerms]
  | cons i rest ih =>
    have hm := nonnegative i (List.mem_cons.mpr (Or.inl rfl))
    have hd := large i (List.mem_cons.mpr (Or.inl rfl))
    have hp := Int.mul_nonneg hm (show 0 ≤ deviationSq i-thresholdSq by omega)
    rw [Int.mul_sub, Int.mul_comm (mass i) thresholdSq] at hp
    have ht := ih
      (fun j hj => nonnegative j (List.mem_cons.mpr (Or.inr hj)))
      (fun j hj => large j (List.mem_cons.mpr (Or.inr hj)))
    simp only [sumTerms, Int.mul_add]
    omega

theorem anisotropic_example :
    weightSum [4,1,16,4] = 25 ∧ squareSum [4,1,16,4] = 289 ∧
      pairGap [4,1,16,4] = 531 := by decide

/-! CXXXVII design: prefix ranking in integer-cleared moment units.
For rational positive axis weights a common positive denominator clears
the mean numerators and its square clears the variance numerators.
The geometric interpretation and Python sorting are separate. -/

theorem weight_sum_positive (a : Int) (xs : List Int)
    (ha : 0 < a) (ht : ∀ b, b ∈ xs → 0 ≤ b) :
    0 < weightSum (a::xs) := by
  have hs := weight_sum_nonnegative xs ht
  change 0 < a + weightSum xs
  omega

/-- Extending a prefix by a nonempty nonnegative block with positive
first weight strictly increases both cleared moment numerators. -/
theorem prefix_moments_strict (pre tail : List Int) (a : Int)
    (ha : 0 < a) (ht : ∀ b, b ∈ tail → 0 ≤ b) :
    weightSum pre < weightSum (pre ++ (a::tail)) ∧
      squareSum pre < squareSum (pre ++ (a::tail)) := by
  have hm := weight_sum_positive a tail ha ht
  have hv := square_sum_positive a tail ha
  constructor
  · change sumTerms id pre < sumTerms id (pre ++ (a::tail))
    rw [sum_append]
    change weightSum pre < weightSum pre + weightSum (a::tail)
    omega
  · change sumTerms (fun b => b*b) pre <
      sumTerms (fun b => b*b) (pre ++ (a::tail))
    rw [sum_append]
    change squareSum pre < squareSum pre + squareSum (a::tail)
    omega

/-- A first-success scan of a list in nonincreasing score order.
The feasibility predicate is supplied; ranking never proves feasibility. -/
def firstFeasible {A : Type} (ok : A → Bool) : List A → Option A
  | [] => none
  | a::rest => if ok a then some a else firstFeasible ok rest

def descending {A : Type} (score : A → Int) : List A → Prop
  | [] => True
  | a::rest => (∀ b, b ∈ rest → score b ≤ score a) ∧ descending score rest

theorem first_feasible_max {A : Type} (score : A → Int) (ok : A → Bool)
    (xs : List A) (winner : A) (ordered : descending score xs)
    (found : firstFeasible ok xs = some winner) :
    winner ∈ xs ∧ ok winner = true ∧
      (∀ b, b ∈ xs → ok b = true → score b ≤ score winner) := by
  induction xs with
  | nil => simp [firstFeasible] at found
  | cons a rest ih =>
    change (∀ b, b ∈ rest → score b ≤ score a) ∧ descending score rest at ordered
    by_cases h : ok a = true
    · have eq : a = winner := by simpa [firstFeasible, h] using found
      subst winner
      refine ⟨List.mem_cons.mpr (Or.inl rfl), h, ?_⟩
      intro b hb _
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Int.le_refl _
      · exact ordered.1 b hb
    · have tailFound : firstFeasible ok rest = some winner := by
        simpa [firstFeasible, h] using found
      obtain ⟨hm, hok, hmax⟩ := ih ordered.2 tailFound
      refine ⟨List.mem_cons.mpr (Or.inr hm), hok, ?_⟩
      intro b hb hbOk
      rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (h hbOk)
      · exact hmax b hb hbOk

theorem first_feasible_none {A : Type} (ok : A → Bool) (xs : List A)
    (h : firstFeasible ok xs = none) :
    ∀ b, b ∈ xs → ok b ≠ true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : ok a = true
    · simp [firstFeasible, ha] at h
    · have ht : firstFeasible ok rest = none := by
        simpa [firstFeasible, ha] using h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact ih ht b hb

/-! CXXXVIII: complementary coordinate masks. The index set models
the supplied chart, not an arbitrary lattice or canonical stage. -/

def retain {I : Type} (keep : I → Bool) (x : I → Int) : I → Int :=
  fun i => if keep i then x i else 0

def discard {I : Type} (keep : I → Bool) (x : I → Int) : I → Int :=
  fun i => if keep i then 0 else x i

theorem mask_kernel {I : Type} (keep : I → Bool) (x : I → Int) :
    discard keep x = (fun _ => 0) ↔ retain keep x = x := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hk : keep i
    · simpa [discard, retain, hk] using hi.symm
    · simp [retain, hk]
  · intro h
    funext i
    have hi := congrFun h i
    cases hk : keep i
    · simpa [discard, retain, hk] using hi.symm
    · simp [discard, hk]

theorem mask_split {I : Type} (keep : I → Bool) (x : I → Int) (i : I) :
    retain keep x i + discard keep x i = x i := by
  cases hk : keep i <;> simp [retain, discard, hk]

/-- Row agreement on every retained coordinate implies agreement of
the corresponding finite linear combination on the mask kernel. -/
theorem masked_row_agreement {I : Type} (indices : List I)
    (keep : I → Bool) (r e x : I → Int)
    (h : ∀ i, i ∈ indices → keep i = true → r i = e i)
    (kernel : discard keep x = (fun _ => 0)) :
    sumTerms (fun i => r i * x i) indices =
      sumTerms (fun i => e i * x i) indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    have ht := ih (fun j hj => h j (List.mem_cons.mpr (Or.inr hj)))
    have hx := congrFun kernel i
    have he : r i * x i = e i * x i := by
      cases hk : keep i
      · have hz : x i = 0 := by simpa [discard, hk] using hx
        simp [hz]
      · rw [h i (List.mem_cons.mpr (Or.inl rfl)) hk]
    simp only [sumTerms, he, ht]

/-- Equal-rank, nonnested selections may reverse the two moment orders. -/
theorem nonnested_moment_reversal :
    weightSum [1,9] < weightSum [5,6] ∧
      squareSum [5,6] < squareSum [1,9] := by decide

/-! CXXXIX: maximal whole-block domain for supplied pulled-back
detectors. Each row is a finite integer-cleared linear functional.
The list of indices represents the source chart; block membership
is supplied, not inferred by Lean. -/

def blockSafe {I K D : Type} (indices : List I) (block : I → K)
    (rows : D → I → Int) (k : K) : Prop :=
  ∀ i, i ∈ indices → block i = k → ∀ d, rows d i = 0

/-- All safe blocks simultaneously annihilate all supplied rows. -/
theorem safe_blocks_sound {I K D : Type} (indices : List I)
    (block : I → K) (rows : D → I → Int)
    (keep : I → Bool) (x : I → Int)
    (safe : ∀ i, i ∈ indices → keep i = true →
      blockSafe indices block rows (block i))
    (kernel : discard keep x = (fun _ => 0)) (d : D) :
    sumTerms (fun i => rows d i * x i) indices = 0 := by
  have h := masked_row_agreement indices keep (rows d) (fun _ => 0) x
    (fun i hi hk => safe i hi hk i hi rfl d) kernel
  rw [h]
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [sumTerms, Int.zero_mul, Int.zero_add]
    exact ih

/-- Any union passing the generator tests is contained in the safe
block set. This is maximality among whole blocks, not all vectors. -/
theorem safe_blocks_maximal {I K D : Type} (indices : List I)
    (block : I → K) (rows : D → I → Int) (chosen : K → Prop)
    (passes : ∀ i, i ∈ indices → chosen (block i) →
      ∀ d, rows d i = 0) :
    ∀ k, chosen k → blockSafe indices block rows k := by
  intro k hk i hi eq d
  apply passes i hi
  rw [eq]
  exact hk

end LatticeConcentration
