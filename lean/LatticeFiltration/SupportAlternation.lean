import LatticeFiltration.SubsetGaps

/-!
Select alternating sites from a circular list of occupied sites, then apply
the arithmetic bounds for residues 3 and 5. Zero amplitudes are omitted. An
unwrapped turn starts at a V site x and ends at its copy x + 30 L. It may
contain arbitrarily many successive sites of the same word.

The last two theorems start with low signed Fourier moments, local signs
of half-angle sines and separation of opposite words. The moment-to-change
bound, subsequence selection, gap checks and integer period bounds are
proved here. Specialization to complex exponentials and the deduction of
separation from cross comparisons are separate.
-/
namespace SupportAlternation

variable {α : Type}

/-- Count changes along a list, starting with the preceding sign b. -/
def changes (s : α → Bool) (b : Bool) : List α → Nat
  | [] => 0
  | y :: ys => (if s y = b then 0 else 1) + changes s (s y) ys

def Alternates (s : α → Bool) (b : Bool) : List α → Prop
  | [] => True
  | y :: ys => s y ≠ b ∧ Alternates s (s y) ys

theorem changes_parity (s : α → Bool) (b : Bool) (xs : List α) (z : α) :
    changes s b (xs ++ [z]) % 2 = if s z = b then 0 else 1 := by
  induction xs generalizing b with
  | nil => simp [changes]; split <;> decide
  | cons y ys ih =>
    have h := ih (s y)
    rw [List.cons_append, changes]
    cases b <;> cases a : s y <;> cases e : s z <;>
      simp [a, e] at h ⊢ <;> omega

/-- Each change can contribute one new representative. We can stop at any
requested length up to the number of changes. -/
theorem alternating_sublist (s : α → Bool) (b : Bool) (xs : List α) (n : Nat)
    (enough : n ≤ changes s b xs) :
    ∃ ys, ys.Sublist xs ∧ ys.length = n ∧ Alternates s b ys := by
  induction xs generalizing b n with
  | nil =>
    simp [changes] at enough
    exact ⟨[], .slnil, enough.symm, trivial⟩
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨[], List.nil_sublist _, rfl, trivial⟩
    | succ n =>
      by_cases h : s x = b
      · simp [changes, h] at enough
        obtain ⟨ys, sub, len, alt⟩ := ih b (n+1) enough
        exact ⟨ys, sub.cons x, len, alt⟩
      · simp only [changes, ite_eq_right h] at enough
        obtain ⟨ys, sub, len, alt⟩ := ih (s x) n (by omega)
        exact ⟨x :: ys, sub.cons_cons x, by simp [len], h, alt⟩

theorem closing_change (s : α → Bool) (b : Bool) (xs : List α) (z : α) :
    changes s b (xs ++ [z]) ≤ changes s b xs + 1 := by
  induction xs generalizing b with
  | nil => simp [changes]; split <;> decide
  | cons x xs ih =>
    have h := ih (s x)
    simp only [List.cons_append, changes]
    omega

theorem alternating_close (s : α → Bool) (b : Bool) (xs : List α) (z : α)
    (alt : Alternates s b xs)
    (parity : (xs.length + 1) % 2 = if s z = b then 0 else 1) :
    Alternates s b (xs ++ [z]) := by
  induction xs generalizing b with
  | nil =>
    have h : s z ≠ b := by intro e; simp [e] at parity
    exact ⟨h, trivial⟩
  | cons x xs ih =>
    obtain ⟨h, ht⟩ := alt
    refine ⟨h, ih (s x) ht ?_⟩
    cases b <;> cases a : s x <;> cases e : s z <;>
      simp [a, e] at parity h ⊢ <;> omega

/-- The selected sites are the first site x and the sublist ys. The
endpoint z is a copy of x. The last site of ys has sign opposite to z. -/
theorem cyclic_selection (s : α → Bool) (x z : α) (xs : List α) (w : Nat)
    (same : s z = s x) (pos : 0 < w)
    (enough : 2*w ≤ changes s (s x) (xs ++ [z])) :
    ∃ ys, ys.Sublist xs ∧ ys.length + 1 = 2*w ∧ Alternates s (s x) (ys ++ [z]) := by
  have h := closing_change s (s x) xs z
  obtain ⟨ys, sub, len, alt⟩ := alternating_sublist s (s x) xs (2*w-1) (by omega)
  refine ⟨ys, sub, by omega, alternating_close s (s x) ys z alt ?_⟩
  rw [ite_eq_left same]
  omega

theorem alternating_prefix (s : α → Bool) (b : Bool) (xs ys : List α)
    (alt : Alternates s b (xs ++ ys)) : Alternates s b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih => exact ⟨alt.1, ih (s x) alt.2⟩

open SubsetGaps

/-- A positive site belongs to U and a negative one belongs to V. -/
def isU (x : Int) : Bool := x % 6 == 3

def Site (x : Int) : Prop := x % 6 = 3 ∨ V x

/-- Pairwise on an increasing lift, including the first site repeated
one full period later. The distance test applies to opposite signs only. -/
def Ordered (A x y : Int) : Prop :=
  Site x ∧ Site y ∧ x < y ∧ (isU x ≠ isU y → 2*A < y-x)

theorem v_sign {x : Int} (h : V x) : isU x = false := by
  unfold V at h
  simp [isU]; omega

theorem site_v {x : Int} (hx : Site x) (h : isU x = false) : V x := by
  simp [isU] at h
  exact hx.resolve_left h

theorem adjacent {A x y : Int} {xs : List Int}
    (ordered : (x :: y :: xs).Pairwise (Ordered A)) : Ordered A x y :=
  (List.pairwise_cons.mp ordered).1 y List.mem_cons_self

theorem to_step {A x u y : Int} (hx : V x) (hu : isU u = true) (hy : V y)
    (left : Ordered A x u) (right : Ordered A u y) : Step A x u y := by
  exact ⟨hx, by simpa [isU] using hu, hy,
    left.2.2.2 (by simp [v_sign hx, hu]), right.2.2.2 (by simp [hu, v_sign hy])⟩

theorem prepend {A x u y z : Int} {n : Nat} (h : Step A x u y)
    (c : Chain A n y z) : Chain A (n+1) x z := by
  induction c with
  | start => exact .extend (.start x) h
  | extend _ edge ih => exact .extend (ih h) edge

theorem alternating_chain {A x z : Int} {xs : List Int} {w : Nat}
    (hx : V x) (hz : V z)
    (ordered : (x :: (xs ++ [z])).Pairwise (Ordered A))
    (len : xs.length+1 = 2*w) (alt : Alternates isU false xs) :
    Chain A w x z := by
  induction w generalizing x xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp at len; omega
    | cons u us =>
      have hu : isU u = true := (Bool.not_eq_false _).mp alt.1
      have left : Ordered A x u := adjacent ordered
      cases us with
      | nil =>
        simp at len
        obtain rfl : n = 0 := by omega
        exact .extend (.start x) (to_step hx hu hz left (adjacent ordered.tail))
      | cons y ys =>
        have right : Ordered A u y := adjacent ordered.tail
        have h : isU y = false := (Bool.not_eq_true _).mp (by rw [← hu]; exact alt.2.1)
        have hy := site_v right.2.1 h
        have rest : Alternates isU false ys := h ▸ alt.2.2
        simp only [List.length_cons] at len
        exact prepend (to_step hx hu hy left right)
          (ih hy ordered.tail.tail (by omega) rest)

/-- Extract exactly w separated V–U–V steps over a whole turn. -/
theorem chain_of_changes {A L x : Int} {xs : List Int} {w : Nat}
    (pos : 0 < w) (hx : V x)
    (ordered : (x :: (xs ++ [x+30*L])).Pairwise (Ordered A))
    (enough : 2*w ≤ changes isU false (xs ++ [x+30*L])) :
    Chain A w x (x+30*L) := by
  have hz : V (x+30*L) := by unfold V at *; omega
  obtain ⟨ys, sub, len, alt⟩ := cyclic_selection isU x (x+30*L) xs w
    (by rw [v_sign hx, v_sign hz]) pos (by rwa [v_sign hx])
  rw [v_sign hx] at alt
  exact alternating_chain (xs := ys) hx hz
    (ordered.sublist ((sub.append_right _).cons_cons x))
    len (alternating_prefix _ _ _ _ alt)

theorem period_bounds {A L x : Int} {xs : List Int} (B : Nat)
    (hx : V x) (ordered : (x :: (xs ++ [x+30*L])).Pairwise (Ordered A))
    (enough : 2*(2*B+1) ≤ changes isU false (xs ++ [x+30*L])) :
    (1 ≤ A → 2*(B : Int)+1 ≤ L) ∧
    (7 ≤ A → 3*(B : Int)+2 ≤ L) ∧
    (10 ≤ A → 2*(2*(B : Int)+1) ≤ L) :=
  cycle_bounds A L x B (chain_of_changes (by omega) hx ordered enough)

/-! ## A finite sign-change certificate

For integers in (x, x+N], a cut indexed by c sits at c - 1/2. For every
change of sign, use the index of the first new site. We include the last
site x+N in the list of samples, without duplicating x. -/

def cuts (s : Int → Bool) (b : Bool) : List Int → List Int
  | [] => []
  | y :: ys =>
    if s y = b then cuts s (s y) ys else y :: cuts s (s y) ys

theorem cuts_length (s : Int → Bool) (b : Bool) (xs : List Int) :
    (cuts s b xs).length = changes s b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons y ys ih =>
    rw [cuts, changes]
    split <;> simp [ih, Nat.add_comm]

theorem cuts_sublist (s : Int → Bool) (b : Bool) (xs : List Int) :
    (cuts s b xs).Sublist xs := by
  induction xs generalizing b with
  | nil => exact .slnil
  | cons y ys ih =>
    rw [cuts]
    split
    · exact (ih (s y)).cons y
    · exact (ih (s y)).cons_cons y

/-- The factor indexed by c is negative precisely for i < c. -/
def flips (i : Int) : List Int → Bool
  | [] => false
  | c :: cs => if i < c then !(flips i cs) else flips i cs

theorem flips_before (s : Int → Bool) (b : Bool) (xs : List Int) (z i : Int)
    (earlier : ∀ c ∈ xs ++ [z], i < c) :
    flips i (cuts s b (xs ++ [z])) = (b != s z) := by
  induction xs generalizing b with
  | nil =>
    have h := earlier z (by simp)
    cases b <;> cases a : s z <;> simp [cuts, a, flips, h]
  | cons y ys ih =>
    rw [List.cons_append] at earlier ⊢
    have h := earlier y List.mem_cons_self
    have e := ih (s y) (fun c hc => earlier c (List.mem_cons_of_mem _ hc))
    rw [cuts]
    split
    · subst b; exact e
    · rw [flips, ite_eq_left h, e]
      cases b <;> cases a : s y <;> cases d : s z <;> simp_all

/-- At each occupied site the parity of the negative factors is exactly
the sign relative to the final site. This includes the closing gap. -/
theorem flips_at (s : Int → Bool) (b : Bool) (xs : List Int) (z i : Int)
    (ordered : (xs ++ [z]).Pairwise (· < ·)) (hi : i ∈ xs ++ [z]) :
    flips i (cuts s b (xs ++ [z])) = (s i != s z) := by
  induction xs generalizing b with
  | nil =>
    simp at hi
    subst i
    rw [List.nil_append, cuts]
    split <;> simp [cuts, flips]
  | cons y ys ih =>
    rw [List.cons_append] at hi ordered ⊢
    obtain ⟨step, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hi with rfl | mem
    · rw [cuts]
      split <;> simp [flips, flips_before s (s _) ys z _ step]
    · have h : ¬ i < y := by have := step i mem; omega
      rw [cuts]
      split <;> simp [flips, h, ih (s y) tail mem]

open Lean.Grind
variable {F : Type} [Field F]

/-- In a complex specialization use the strictly positive real ray. -/
structure Positive (F : Type) [Field F] where
  mem : F → Prop
  one : mem 1
  nonzero : ¬ mem 0
  add : ∀ {r t}, mem r → mem t → mem (r+t)
  mul : ∀ {r t}, mem r → mem t → mem (r*t)

def signed (b : Bool) (x : F) : F := if b then -x else x

theorem signed_mul (b d : Bool) (x y : F) :
    signed (b != d) (x*y) = signed b x * signed d y := by
  cases b <;> cases d <;> simp [signed, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

/-- Write h(i) = exp(iθᵢ/2). Each half-angle sine is a linear combination
of h and h⁻¹. For a cut at angle φ use a = exp(-iφ/2)/(2i),
b = -exp(iφ/2)/(2i). -/
def factor (h a b : Int → F) (i c : Int) : F :=
  a c * h i + b c * (h i)^(-1 : Int)

def product (h a b : Int → F) (i : Int) : List Int → F
  | [] => 1
  | c :: cs => factor h a b i c * product h a b i cs

theorem product_sign (p : Positive F) (h a b : Int → F) (i : Int) (cs : List Int)
    (sign : ∀ c ∈ cs, p.mem (signed (decide (i < c)) (factor h a b i c))) :
    p.mem (signed (flips i cs) (product h a b i cs)) := by
  induction cs with
  | nil => exact p.one
  | cons c cs ih =>
    have tail := ih (fun z hz => sign z (List.mem_cons_of_mem _ hz))
    have head := sign c List.mem_cons_self
    have splitSign : flips i (c :: cs) = (decide (i < c) != flips i cs) := by
      rw [flips]
      split <;> cases f : flips i cs <;> simp_all
    rw [splitSign, product, signed_mul]
    exact p.mul head tail

def weighted (μ h : Int → F) (k : Int) (xs : List Int) : F :=
  (xs.map (fun i => μ i * h i ^ k)).sum

def tested (μ h a b : Int → F) (k : Int) (cs xs : List Int) : F :=
  (xs.map (fun i => μ i * h i ^ k * product h a b i cs)).sum

/-- Multiplication by one half-angle factor makes two frequency shifts. -/
theorem tested_cons (μ h a b : Int → F) (k c : Int) (cs xs : List Int)
    (nz : ∀ i ∈ xs, h i ≠ 0) :
    tested μ h a b k (c :: cs) xs =
      a c * tested μ h a b (k+1) cs xs + b c * tested μ h a b (k+(-1)) cs xs := by
  induction xs with
  | nil => simp [tested, Semiring.mul_zero, AddCommMonoid.add_zero]
  | cons i xs ih =>
    have e := ih (fun j hj => nz j (List.mem_cons_of_mem _ hj))
    have ne := nz i List.mem_cons_self
    simp only [tested, List.map_cons, List.sum_cons, product, factor,
      Field.zpow_add ne k 1, Field.zpow_add ne k (-1), Field.zpow_one] at e ⊢
    grind

/-- The original Fourier modes are powers of the squared half-angle node. -/
def Moments (μ h : Int → F) (xs : List Int) (w : Nat) : Prop :=
  ∀ d : Int, -(w : Int) < d → d < (w : Int) →
    weighted μ (fun i => h i * h i) d xs = 0

theorem double_exponent (x : F) (nz : x ≠ 0) (d : Int) :
    x^(2*d) = (x*x)^d := by
  rw [show 2*d = d+d by omega, Field.zpow_add nz]
  cases d with
  | ofNat n =>
    change x^(n : Int) * x^(n : Int) = (x*x)^(n : Int)
    rw [Field.zpow_natCast, Field.zpow_natCast, CommSemiring.mul_pow]
  | negSucc n =>
    rw [Int.negSucc_eq, Field.zpow_neg, Field.zpow_neg,
      show (n : Int)+1 = ((n+1 : Nat) : Int) by omega,
      Field.zpow_natCast, Field.zpow_natCast, CommSemiring.mul_pow, Field.inv_mul]

/-- After an even number of factors, only whole frequencies occur.
The remaining exponent interval is required to stay in the tested band. -/
theorem tested_zero (μ h a b : Int → F) (k : Int) (cs xs : List Int) (w : Nat)
    (nz : ∀ i ∈ xs, h i ≠ 0) (mom : Moments μ h xs w)
    (parity : (k + (cs.length : Int)) % 2 = 0)
    (lo : -2*(w : Int) < k - (cs.length : Int))
    (hi : k + (cs.length : Int) < 2*(w : Int)) :
    tested μ h a b k cs xs = 0 := by
  induction cs generalizing k with
  | nil =>
    simp at parity lo hi
    have eq : k = 2*(k/2) := by omega
    rw [eq]
    rw [← mom (k/2) (by omega) (by omega)]
    unfold tested weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [product, Semiring.mul_one, double_exponent _ (nz i hi)]
  | cons c cs ih =>
    simp only [List.length_cons, Int.natCast_succ] at parity lo hi
    rw [tested_cons _ _ _ _ _ _ _ _ nz, ih (k+1) (by omega) (by omega) (by omega),
      ih (k+(-1)) (by omega) (by omega) (by omega), Semiring.mul_zero,
      Semiring.mul_zero, AddCommMonoid.add_zero]

theorem sum_positive (p : Positive F) (xs : List Int) (z : Int) (f : Int → F)
    (pos : ∀ i ∈ xs ++ [z], p.mem (f i)) :
    p.mem (((xs ++ [z]).map f).sum) := by
  induction xs with
  | nil => simpa [AddCommMonoid.add_zero] using pos z (by simp)
  | cons i xs ih =>
    rw [List.cons_append] at pos ⊢
    rw [List.map_cons, List.sum_cons]
    exact p.add (pos i List.mem_cons_self)
      (ih (fun j hj => pos j (List.mem_cons_of_mem _ hj)))

/-- The gap product on exactly the chosen cuts is aligned with the signed
masses. The overall orientation is fixed by the final sample z. -/
theorem aligned_product (p : Positive F) (s : Int → Bool) (μ h a b : Int → F)
    (xs : List Int) (z : Int)
    (ordered : (xs ++ [z]).Pairwise (· < ·))
    (mass : ∀ i ∈ xs ++ [z], p.mem (signed (s i != s z) (μ i)))
    (sines : ∀ i ∈ xs ++ [z], ∀ c ∈ xs ++ [z],
      p.mem (signed (decide (i < c)) (factor h a b i c))) :
    p.mem (tested μ h a b 0 (cuts s (s z) (xs ++ [z])) (xs ++ [z])) := by
  unfold tested
  apply sum_positive
  intro i hi
  have hp := product_sign p h a b i (cuts s (s z) (xs ++ [z]))
    (fun c hc => sines i hi c ((cuts_sublist s (s z) _).subset hc))
  rw [flips_at s (s z) xs z i ordered hi] at hp
  have both := p.mul (mass i hi) hp
  rw [← signed_mul] at both
  simpa [signed, Field.zpow_zero, Semiring.mul_one] using both

/-- Finite sign-change theorem. The low moments force at least 2w changes
on a turn. In the complex specialization h and the cut coefficients use
the same increasing lift of angles. Their local sine signs are inputs.
All expansion, sign propagation and summation are proved here. -/
theorem changes_of_moments (p : Positive F) (s : Int → Bool) (μ h a b : Int → F)
    (xs : List Int) (z : Int) (w : Nat)
    (ordered : (xs ++ [z]).Pairwise (· < ·))
    (nz : ∀ i ∈ xs ++ [z], h i ≠ 0)
    (mass : ∀ i ∈ xs ++ [z], p.mem (signed (s i != s z) (μ i)))
    (sines : ∀ i ∈ xs ++ [z], ∀ c ∈ xs ++ [z],
      p.mem (signed (decide (i < c)) (factor h a b i c)))
    (mom : Moments μ h (xs ++ [z]) w) :
    2*w ≤ changes s (s z) (xs ++ [z]) := by
  have aligned := aligned_product p s μ h a b xs z ordered mass sines
  have parity := changes_parity s (s z) xs z
  rw [ite_eq_left rfl] at parity
  by_cases count : 2*w ≤ changes s (s z) (xs ++ [z])
  · exact count
  · have zero := tested_zero μ h a b 0 (cuts s (s z) (xs ++ [z])) _ w nz mom
      (by rw [cuts_length]; omega) (by rw [cuts_length]; omega) (by rw [cuts_length]; omega)
    rw [zero] at aligned
    exact (p.nonzero aligned).elim

/-- Directed spacing, including the final step to the lifted endpoint. -/
def Gaps (A x : Int) : List Int → Prop
  | [] => True
  | y :: ys => 2*A < y-x ∧ Gaps A y ys

theorem alternating_gaps {A x : Int} {s : Int → Bool} {xs : List Int}
    (ordered : (x :: xs).Pairwise (fun i j => s i ≠ s j → 2*A < j-i))
    (alt : Alternates s (s x) xs) : Gaps A x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨step, tail⟩ := List.pairwise_cons.mp ordered
    exact ⟨step y List.mem_cons_self (Ne.symm alt.1), ih tail alt.2⟩

/-- This direction of the packing criterion works for any two signed site
classes, with N the circumference and z = x + N the lifted endpoint.
The signed masses are positive on the class of x, negative on the other. -/
theorem packing_of_moments (A N x : Int) (xs : List Int) (w : Nat) (hw : 0 < w)
    (p : Positive F) (s : Int → Bool) (μ h a b : Int → F)
    (same : s (x+N) = s x)
    (ordered : (x :: (xs ++ [x+N])).Pairwise (· < ·))
    (separated : (x :: (xs ++ [x+N])).Pairwise (fun i j => s i ≠ s j → 2*A < j-i))
    (nz : ∀ i ∈ xs ++ [x+N], h i ≠ 0)
    (mass : ∀ i ∈ xs ++ [x+N], p.mem (signed (s i != s x) (μ i)))
    (sines : ∀ i ∈ xs ++ [x+N], ∀ c ∈ xs ++ [x+N],
      p.mem (signed (decide (i < c)) (factor h a b i c)))
    (mom : Moments μ h (xs ++ [x+N]) w) :
    ∃ ys, ys.Sublist xs ∧ ys.length + 1 = 2*w ∧
      Alternates s (s x) (ys ++ [x+N]) ∧ Gaps A x (ys ++ [x+N]) := by
  have enough := changes_of_moments p s μ h a b xs (x+N) w
    ordered.tail nz (by simpa only [same] using mass) sines mom
  rw [same] at enough
  obtain ⟨ys, sub, len, alt⟩ := cyclic_selection s x (x+N) xs w same hw enough
  have selected := separated.sublist ((sub.append_right [x+N]).cons_cons x)
  exact ⟨ys, sub, len, alt, alternating_gaps selected alt⟩

/-- The q = 5 lower bounds from signed moments and separation, without
assuming an alternating chain or a count of the runs. In this statement
x is a V site and μ is the mass of V minus the mass of U. -/
theorem period_bounds_of_moments {A L x : Int} {xs : List Int} (B : Nat)
    (p : Positive F) (μ h a b : Int → F) (hx : V x)
    (ordered : (x :: (xs ++ [x+30*L])).Pairwise (Ordered A))
    (nz : ∀ i ∈ xs ++ [x+30*L], h i ≠ 0)
    (mass : ∀ i ∈ xs ++ [x+30*L], p.mem (signed (isU i) (μ i)))
    (sines : ∀ i ∈ xs ++ [x+30*L], ∀ c ∈ xs ++ [x+30*L],
      p.mem (signed (decide (i < c)) (factor h a b i c)))
    (mom : Moments μ h (xs ++ [x+30*L]) (2*B+1)) :
    (1 ≤ A → 2*(B : Int)+1 ≤ L) ∧
    (7 ≤ A → 3*(B : Int)+2 ≤ L) ∧
    (10 ≤ A → 2*(2*(B : Int)+1) ≤ L) := by
  have hz : V (x+30*L) := by unfold V at *; omega
  have linear : (xs ++ [x+30*L]).Pairwise (· < ·) :=
    ordered.tail.imp (fun e => e.2.2.1)
  have bound := changes_of_moments p isU μ h a b xs (x+30*L) (2*B+1)
    linear nz (by simpa [v_sign hz] using mass) sines mom
  rw [v_sign hz] at bound
  exact period_bounds B hx ordered bound

end SupportAlternation
