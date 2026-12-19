import Std

/-!
Interpolation for selected sites on the circle. All identities are over
an arbitrary field. No analytic interpolation or determinant theorem is
assumed. We remove one node by multiplying the numerator by a linear
factor, and then compare two orders of removal. The same calculation
gives Vandermonde independence. Half-angle identities and the signs of
real sine factors enter as hypotheses in the final specialization.
-/
namespace SupportInterpolation
open Lean.Grind

variable {F : Type} [Field F] [DecidableEq F]

/-- On a list of distinct nodes this is the product over y ≠ z of z - y.
At a node z this is the denominator H'(z) for the nodal polynomial H. -/
def denominator (z : F) : List F → F
  | [] => 1
  | y :: ys => (if z = y then 1 else z - y) * denominator z ys

theorem denominator_ne_zero (z : F) (xs : List F) : denominator z xs ≠ 0 := by
  induction xs with
  | nil => exact Ne.symm Field.zero_ne_one
  | cons y ys ih =>
    rw [denominator]
    intro h
    rcases Field.of_mul_eq_zero h with h | h
    · split at h
      · exact Field.zero_ne_one h.symm
      · exact absurd (AddCommGroup.sub_eq_zero_iff.mp h) (by assumption)
    · exact ih h

/-- Barycentric sum of the monomial of degree d. -/
def moment (xs : List F) (d : Nat) : F :=
  (xs.map (fun z => z^d / denominator z xs)).sum

omit [DecidableEq F] in
private theorem sum_linear (xs : List F) (f g : F → F) (c : F) :
    (xs.map (fun z => f z + c * g z)).sum =
    (xs.map f).sum + c * (xs.map g).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero, AddCommMonoid.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem moment_swap (a b : F) (xs : List F) (d : Nat) :
    moment (a :: b :: xs) d = moment (b :: a :: xs) d := by
  have swap : (fun z => z^d / denominator z (a :: b :: xs)) =
      (fun z => z^d / denominator z (b :: a :: xs)) := by
    funext z
    simp only [denominator]
    grind
  unfold moment
  rw [swap]
  simp only [List.map_cons, List.sum_cons]
  grind

/-- The factor z - a cancels the contribution of the node a, and it
removes that factor from every other denominator. -/
theorem moment_step (a : F) (xs : List F) (d : Nat) (ha : a ∉ xs) :
    moment (a :: xs) (d+1) = moment xs d + a * moment (a :: xs) d := by
  let f := fun z => z^d / denominator z xs
  let g := fun z => z^d / denominator z (a :: xs)
  have tail : xs.map (fun z => z^(d+1) / denominator z (a :: xs)) =
      xs.map (fun z => f z + a * g z) := by
    apply List.map_congr_left
    intro z hz
    have ne : z ≠ a := fun e => ha (e ▸ hz)
    have nz : z - a ≠ 0 := fun h => ne (AddCommGroup.sub_eq_zero_iff.mp h)
    have cancel := Field.mul_inv_cancel nz
    dsimp [f,g]
    rw [denominator, ite_eq_right ne, Semiring.pow_succ]
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind
  unfold moment
  rw [List.map_cons, List.sum_cons, tail, sum_linear]
  simp only [List.map_cons, List.sum_cons]
  change a^(d+1) / denominator a (a :: xs) + ((xs.map f).sum + a * (xs.map g).sum) =
    (xs.map f).sum + a * (g a + (xs.map g).sum)
  have head : a^(d+1) / denominator a (a :: xs) = a * g a := by
    dsimp [g]
    rw [Semiring.pow_succ, Field.mul_div, CommSemiring.mul_comm a]
  rw [head]
  grind

/-- Divided differences at arbitrary degree, with the denominator left
on the left-hand side so that the identity is valid without division. -/
theorem divided_difference (a b : F) (xs : List F) (d : Nat)
    (distinct : (a :: b :: xs).Nodup) :
    (a - b) * moment (a :: b :: xs) d =
      moment (a :: xs) d - moment (b :: xs) d := by
  simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at distinct
  have ha : a ∉ b :: xs := by simpa [List.mem_cons] using distinct.1
  have hb : b ∉ a :: xs := by
    simp only [List.mem_cons, _root_.not_or]
    exact ⟨Ne.symm distinct.1.1, distinct.2.1⟩
  have first := moment_step a (b :: xs) d ha
  have second := moment_step b (a :: xs) d hb
  rw [← moment_swap a b xs (d+1), ← moment_swap a b xs d] at second
  grind

private theorem constant_pair (a b : F) (xs : List F)
    (distinct : (a :: b :: xs).Nodup) :
    moment (a :: b :: xs) 0 = 0 := by
  induction xs generalizing a b with
  | nil =>
    have diff := divided_difference a b [] 0 distinct
    have single (x : F) : moment [x] 0 = 1 := by
      simp [moment, denominator, Semiring.pow_zero, Field.div_eq_mul_inv,
        Field.inv_one, Semiring.mul_one, AddCommMonoid.add_zero]
    rw [single, single] at diff
    have eq := List.nodup_cons.mp distinct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at eq
    grind
  | cons c xs ih =>
    have diff := divided_difference a b (c :: xs) 0 distinct
    have h := List.nodup_cons.mp distinct
    have ac : (a :: c :: xs).Nodup := by
      apply List.nodup_cons.mpr
      exact ⟨fun hc => h.1 (.tail _ hc), (List.nodup_cons.mp h.2).2⟩
    rw [ih a c ac, ih b c h.2] at diff
    have ne : a ≠ b := fun he => h.1 (he ▸ List.mem_cons_self)
    grind

/-- Barycentric weights annihilate every monomial below degree n - 1
at n distinct nodes. -/
theorem moment_zero (xs : List F) (d : Nat) (distinct : xs.Nodup)
    (below : d + 1 < xs.length) : moment xs d = 0 := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp at below
    | [a] => simp at below
    | a :: b :: ys => exact constant_pair a b ys distinct
  | succ d ih =>
    cases xs with
    | nil => simp at below
    | cons a xs =>
      have h := List.nodup_cons.mp distinct
      have ha := ih (a :: xs) distinct (by omega)
      have ht := ih xs h.2 (by simp only [List.length_cons] at below; omega)
      rw [moment_step a xs d h.1, ha, ht, Semiring.mul_zero, AddCommMonoid.add_zero]

/-- The first monomial beyond this vanishing interval gives exactly one. -/
theorem moment_one (xs : List F) (d : Nat) (distinct : xs.Nodup)
    (degree : d + 1 = xs.length) : moment xs d = 1 := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp at degree
    | [a] =>
      simp [moment, denominator, Semiring.pow_zero, Field.div_eq_mul_inv,
        Field.inv_one, Semiring.mul_one, AddCommMonoid.add_zero]
    | a :: b :: xs => simp only [List.length_cons] at degree; omega
  | succ d ih =>
    cases xs with
    | nil => simp at degree
    | cons a xs =>
      have h := List.nodup_cons.mp distinct
      have ha := moment_zero (a :: xs) d distinct (by omega)
      have ht := ih xs h.2 (by simp only [List.length_cons] at degree; omega)
      rw [moment_step a xs d h.1, ha, ht, Semiring.mul_zero, AddCommMonoid.add_zero]

/-- At the nodes this is c_j = z_j^(w−1) / H'(z_j). -/
def coefficient (w : Nat) (xs : List F) (z : F) : F :=
  z^(w-1) / denominator z xs

theorem coefficient_ne_zero (w : Nat) (xs : List F) (z : F) (hz : z ≠ 0) :
    coefficient w xs z ≠ 0 := by
  intro h
  rw [coefficient, Field.div_eq_mul_inv] at h
  rcases Field.of_mul_eq_zero h with h | h
  · exact hz (Field.of_pow_eq_zero z _ h)
  · exact denominator_ne_zero z xs (Field.inv_eq_zero_iff.mp h)

/-- Signed exponent d is converted to the ordinary exponent w−1+d. -/
theorem shift_moment (w : Nat) (xs : List F) (d : Int) (nz : ∀ z ∈ xs, z ≠ 0)
    (lo : 1 - (w : Int) ≤ d) (hw : 0 < w) :
    (xs.map (fun z => coefficient w xs z * z^d)).sum =
      moment xs ((w : Int)-1+d).toNat := by
  unfold moment
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have shift : ((w : Int)-1+d).toNat.cast (R := Int) = ((w-1 : Nat) : Int) + d := by omega
  unfold coefficient
  rw [Field.div_mul, ← Field.zpow_natCast z (w-1),
    ← Field.zpow_add (nz z hz), ← shift, Field.zpow_natCast]

/-- Complete interpolation identity needed by a width-w Fourier band.
The nodes may be any 2w distinct nonzero field elements. -/
theorem signed_moments (w : Nat) (xs : List F) (len : xs.length = 2*w)
    (distinct : xs.Nodup) (nz : ∀ z ∈ xs, z ≠ 0)
    (d : Int) (lo : 1 - (w : Int) ≤ d) (hi : d ≤ (w : Int) - 1) :
    (xs.map (fun z => coefficient w xs z * z^d)).sum = 0 := by
  rw [shift_moment w xs d nz lo (by omega)]
  exact moment_zero _ _ distinct (by omega)

/-- The next frequency is never zero for these coefficients. -/
theorem first_omitted (w : Nat) (hw : 0 < w) (xs : List F) (len : xs.length = 2*w)
    (distinct : xs.Nodup) (nz : ∀ z ∈ xs, z ≠ 0) :
    (xs.map (fun z => coefficient w xs z * z^(w : Int))).sum = 1 := by
  rw [shift_moment w xs _ nz (by omega) hw]
  exact moment_one _ _ distinct (by omega)

/-- Polynomial evaluation with coefficients in descending degree order. -/
def evaluate (z : F) : List F → F
  | [] => 0
  | a :: cs => evaluate z cs + a * z^cs.length

def extract (xs cs : List F) : F :=
  (xs.map (fun z => evaluate z cs / denominator z xs)).sum

private theorem extract_cons (xs cs : List F) (a : F) :
    extract xs (a :: cs) = extract xs cs + a * moment xs cs.length := by
  unfold extract moment
  rw [← sum_linear]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  rw [evaluate]
  simp only [Field.div_eq_mul_inv]
  grind

omit [DecidableEq F] in
private theorem sum_of_zeros (xs : List F) (g : F → F)
    (h : ∀ z ∈ xs, g z = 0) : (xs.map g).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [List.map_cons, List.sum_cons, h z List.mem_cons_self,
      ih (fun y hy => h y (.tail _ hy)), AddCommMonoid.add_zero]

theorem extract_below (xs cs : List F) (distinct : xs.Nodup)
    (below : cs.length < xs.length) : extract xs cs = 0 := by
  induction cs with
  | nil =>
    apply sum_of_zeros
    intro z _
    rw [evaluate, Field.div_eq_mul_inv, Semiring.zero_mul]
  | cons a cs ih =>
    rw [List.length_cons] at below
    rw [extract_cons, moment_zero xs cs.length distinct below,
      ih (by omega), Semiring.mul_zero, AddCommMonoid.add_zero]

/-- At as many distinct nodes as coefficients, the barycentric sum
recovers the highest coefficient of the polynomial. -/
theorem leading_coefficient (xs cs : List F) (a : F) (distinct : xs.Nodup)
    (degree : cs.length+1 = xs.length) : extract xs (a :: cs) = a := by
  rw [extract_cons, extract_below xs cs distinct (by omega),
    moment_one xs _ distinct degree, Semiring.mul_one, AddCommMonoid.zero_add]

private theorem vandermonde_square (xs cs : List F) (distinct : xs.Nodup)
    (len : cs.length = xs.length) (vanish : ∀ z ∈ xs, evaluate z cs = 0) :
    ∀ a ∈ cs, a = 0 := by
  induction cs generalizing xs with
  | nil => simp
  | cons a cs ih =>
    have zero : extract xs (a :: cs) = 0 := by
      apply sum_of_zeros
      intro z hz
      rw [vanish z hz, Field.div_eq_mul_inv, Semiring.zero_mul]
    rw [leading_coefficient xs cs a distinct len] at zero
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have tail : ∀ z ∈ xs, evaluate z cs = 0 := by
        intro z hz
        have h := vanish z (.tail _ hz)
        rwa [evaluate, zero, Semiring.zero_mul, AddCommMonoid.add_zero] at h
      intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · exact he.trans zero
      · exact ih xs (List.nodup_cons.mp distinct).2 (by simpa using len) tail c ht

/-- A polynomial with m coefficients vanishing on at least m distinct
nodes has only zero coefficients. Zero is allowed as a node here. -/
theorem vandermonde (xs cs : List F) (distinct : xs.Nodup)
    (len : cs.length ≤ xs.length) (vanish : ∀ z ∈ xs, evaluate z cs = 0) :
    ∀ a ∈ cs, a = 0 := by
  apply vandermonde_square (xs.take cs.length) cs distinct.take
  · rw [List.length_take, Nat.min_eq_left len]
  · exact fun z hz => vanish z (List.mem_of_mem_take hz)

/-- Consecutive powers, starting at an arbitrary signed frequency k.
The first coefficient multiplies z^(k + cs.length - 1). -/
def evaluateBand (z : F) (k : Int) : List F → F
  | [] => 0
  | a :: cs => evaluateBand z k cs + a * z^(k + (cs.length : Int))

omit [DecidableEq F] in
theorem evaluateBand_eq (z : F) (hz : z ≠ 0) (k : Int) (cs : List F) :
    evaluateBand z k cs = z^k * evaluate z cs := by
  induction cs with
  | nil => rw [evaluateBand, evaluate, Semiring.mul_zero]
  | cons a cs ih =>
    rw [evaluateBand, evaluate, ih, Field.zpow_add hz, Field.zpow_natCast]
    grind

/-- Any consecutive band of at most n characters is linearly independent
on n distinct nonzero sites. Arbitrary nonvanishing site amplitudes are
allowed in the relation. In the sieve code k = -B, m = 2B+1. -/
theorem band_independent (xs cs : List F) (k : Int) (v : F → F)
    (distinct : xs.Nodup) (len : cs.length ≤ xs.length)
    (nz : ∀ z ∈ xs, z ≠ 0) (occupied : ∀ z ∈ xs, v z ≠ 0)
    (vanish : ∀ z ∈ xs, v z * evaluateBand z k cs = 0) :
    ∀ a ∈ cs, a = 0 := by
  apply vandermonde xs cs distinct len
  intro z hz
  have h := (Field.of_mul_eq_zero (vanish z hz)).resolve_left (occupied z hz)
  rw [evaluateBand_eq z (nz z hz)] at h
  apply (Field.of_mul_eq_zero h).resolve_left
  intro bad
  have unit := Field.zpow_add (nz z hz) k (-k)
  rw [Int.add_right_neg, Field.zpow_zero, bad, Semiring.zero_mul] at unit
  exact Field.zero_ne_one unit.symm

/-! In the application b = 2i, t(z) = exp(iθ/2) for the angle belonging
to z, and s(z,y) = sin((θ_z−θ_y)/2) away from the diagonal. Set s(z,z)
to one as a convention for omitting the diagonal from a product.
The complex half-angle identity is an explicit hypothesis below. -/

private theorem product_split (xs : List F) (b : F) (t : F → F) (s : F → F → F)
    (z : F) (distinct : xs.Nodup) (diag : s z z = 1)
    (diff : ∀ y ∈ xs, z ≠ y → z - y = b * t z * t y * s z y) :
    (if z ∈ xs then b * t z * t z else 1) * denominator z xs =
      (b * t z)^xs.length * (xs.map t).prod * (xs.map (s z)).prod := by
  induction xs with
  | nil =>
    simp [denominator, Semiring.pow_zero, Semiring.mul_one]
  | cons y ys ih =>
    have h := List.nodup_cons.mp distinct
    have e := ih h.2 (fun u hu => diff u (.tail _ hu))
    simp only [denominator, List.map_cons, List.prod_cons, List.length_cons,
      Semiring.pow_succ, List.mem_cons]
    by_cases ne : z = y
    · subst y
      rw [ite_eq_right h.1] at e
      simp only [diag, true_or, ↓reduceIte]
      grind
    · have d := diff y List.mem_cons_self ne
      simp only [ne, false_or, ↓reduceIte]
      rw [d]
      grind

/-- Common factor that turns the interpolation coefficients into
reciprocal real products in the complex application. -/
def scale (xs : List F) (w : Nat) (b : F) (t : F → F) : F :=
  b^(2*w-1) * (xs.map t).prod

/-- Algebraic part of the half-angle product computation. -/
theorem rescale (xs : List F) (w : Nat) (len : xs.length = 2*w)
    (distinct : xs.Nodup) (b : F) (hb : b ≠ 0) (t : F → F) (s : F → F → F)
    (z : F) (hz : z ∈ xs) (nz : z ≠ 0) (square : t z * t z = z)
    (diag : s z z = 1) (diff : ∀ y ∈ xs, z ≠ y → z - y = b * t z * t y * s z y) :
    scale xs w b t * coefficient w xs z = (xs.map (s z)).prod⁻¹ := by
  have hw : w > 0 := by
    have pos := List.length_pos_of_mem hz
    omega
  have pw : (t z)^(2*w) = z^w := by
    rw [show 2*w = w+w by omega, Semiring.pow_add, ← CommSemiring.mul_pow, square]
  have e := product_split xs b t s z distinct diag diff
  rw [ite_eq_left hz, len, CommSemiring.mul_pow, pw,
    show 2*w = 2*w-1+1 by omega, Semiring.pow_succ b,
    show z^w = z^(w-1) * z by rw [← Semiring.pow_succ, Nat.sub_add_cancel hw]] at e
  have fact : denominator z xs = scale xs w b t * z^(w-1) * (xs.map (s z)).prod := by
    unfold scale
    grind
  apply Field.eq_inv_of_mul_eq_one
  unfold coefficient
  have f := Field.mul_inv_cancel (denominator_ne_zero z xs)
  rw [Field.div_eq_mul_inv]
  grind

omit [DecidableEq F] in
private theorem sum_scale (xs : List F) (g : F → F) (b : F) :
    (xs.map (fun x => b * g x)).sum = b * (xs.map g).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

variable {R : Type} [Field R]

/-- Real weights in the complex application, with the diagonal omitted
via the convention s(z,z) = 1. -/
def realWeight (xs : List F) (s : F → F → R) (z : F) : R :=
  (xs.map (s z)).prod⁻¹

/-- The reciprocal products satisfy all the centered moment conditions.
Here ι is the inclusion of the real field into the complex field. Only
the multiplicative laws and the supplied factorization are needed. -/
theorem product_moments (xs : List F) (w : Nat) (len : xs.length = 2*w)
    (distinct : xs.Nodup) (nz : ∀ z ∈ xs, z ≠ 0)
    (ι : R → F) (ιone : ι 1 = 1) (ιmul : ∀ a b, ι (a*b) = ι a * ι b)
    (ιinv : ∀ a, ι a⁻¹ = (ι a)⁻¹)
    (b : F) (hb : b ≠ 0) (t : F → F) (s : F → F → R)
    (square : ∀ z ∈ xs, t z * t z = z) (diag : ∀ z ∈ xs, s z z = 1)
    (diff : ∀ z ∈ xs, ∀ y ∈ xs, z ≠ y → z - y = b * t z * t y * ι (s z y))
    (d : Int) (lo : 1 - (w : Int) ≤ d) (hi : d ≤ (w : Int) - 1) :
    (xs.map (fun z => ι (realWeight xs s z) * z^d)).sum = 0 := by
  have prod (ys : List F) (z : F) :
      ι (ys.map (s z)).prod = (ys.map (fun y => ι (s z y))).prod := by
    induction ys with
    | nil => exact ιone
    | cons y ys ih => simp only [List.map_cons, List.prod_cons, ιmul, ih]
  let r := scale xs w b t
  let f := fun z => coefficient w xs z * z^d
  have changeWeight : xs.map (fun z => ι (realWeight xs s z) * z^d) =
      xs.map (fun z => r * f z) := by
    apply List.map_congr_left
    intro z hz
    have e := rescale xs w len distinct b hb t (fun z y => ι (s z y)) z hz (nz z hz)
      (square z hz) (by rw [diag z hz, ιone]) (diff z hz)
    unfold realWeight
    rw [ιinv, prod, ← e, Semiring.mul_assoc]
  rw [changeWeight, sum_scale]
  unfold f
  rw [signed_moments w xs len distinct nz d lo hi, Semiring.mul_zero]

section Signs

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

omit [DecidableEq F] [Field F] in
private theorem negative_factors (ys : List F) (f : F → R) (hn : ∀ y ∈ ys, f y < 0) :
    (ys.length % 2 = 0 → 0 < (ys.map f).prod) ∧
    (ys.length % 2 = 1 → (ys.map f).prod < 0) := by
  induction ys with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil]
    exact ⟨fun _ => OrderedRing.zero_lt_one, by omega⟩
  | cons y ys ih =>
    have h := ih (fun u hu => hn u (.tail _ hu))
    have yneg := hn y List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    constructor
    · intro he
      exact OrderedRing.mul_pos_of_neg_of_neg yneg (h.2 (by omega))
    · intro ho
      exact OrderedRing.mul_neg_of_neg_of_pos yneg (h.1 (by omega))

omit [DecidableEq F] [Field F] in
/-- The factors before the selected node are positive and those after it
are negative. Hence consecutive real weights have opposite signs. -/
theorem alternating_weight (before after : List F) (z : F) (s : F → F → R)
    (diag : s z z = 1)
    (pos : ∀ y ∈ before, 0 < s z y) (neg : ∀ y ∈ after, s z y < 0) :
    (after.length % 2 = 0 → 0 < realWeight (before ++ z :: after) s z) ∧
    (after.length % 2 = 1 → realWeight (before ++ z :: after) s z < 0) := by
  unfold realWeight
  rw [Field.IsOrdered.inv_pos_iff, Field.IsOrdered.inv_neg_iff]
  induction before with
  | nil =>
    rw [List.nil_append, List.map_cons, List.prod_cons, diag, Semiring.one_mul]
    exact negative_factors after (s z) neg
  | cons y ys ih =>
    have h := ih (fun u hu => pos u (.tail _ hu))
    have ypos := pos y List.mem_cons_self
    rw [List.cons_append, List.map_cons, List.prod_cons]
    exact ⟨fun he => OrderedRing.mul_pos ypos (h.1 he),
      fun ho => OrderedRing.mul_neg_of_pos_of_neg ypos (h.2 ho)⟩

end Signs

/-- Masses here have already been included in the complex field.
Dividing by their sum normalizes the squared amplitudes. -/
def normalize (xs : List F) (u : F → F) (z : F) : F :=
  u z / (xs.map u).sum

omit [DecidableEq F] in
private theorem normalized_sum (xs : List F) (u : F → F) (d : Int) :
    (xs.map (fun z => normalize xs u z * z^d)).sum =
      (xs.map u).sum⁻¹ * (xs.map (fun z => u z * z^d)).sum := by
  rw [← sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  rw [normalize, Field.div_eq_mul_inv]
  grind

omit [DecidableEq F] in
theorem total_one (xs : List F) (u : F → F) (nz : (xs.map u).sum ≠ 0) :
    (xs.map (normalize xs u)).sum = 1 := by
  have h := normalized_sum xs u 0
  simpa only [Field.zpow_zero, Semiring.mul_one, Field.inv_mul_cancel nz] using h

omit [DecidableEq F] in
/-- Split the signed masses as u − v. The zero moment forces equal totals.
After independent normalization each side still has every tested moment
equal to the other. The positive mass of u is used only via nonvanishing. -/
theorem normalized_moments (xs : List F) (u v : F → F) (w : Nat) (hw : 0 < w)
    (nz : (xs.map u).sum ≠ 0)
    (vanish : ∀ d : Int, 1 - (w : Int) ≤ d → d ≤ (w : Int) - 1 →
      (xs.map (fun z => (u z - v z) * z^d)).sum = 0) :
    (xs.map u).sum = (xs.map v).sum ∧
    (xs.map (normalize xs u)).sum = 1 ∧ (xs.map (normalize xs v)).sum = 1 ∧
    ∀ d : Int, 1 - (w : Int) ≤ d → d ≤ (w : Int) - 1 →
      (xs.map (fun z => normalize xs u z * z^d)).sum =
      (xs.map (fun z => normalize xs v z * z^d)).sum := by
  have equal (d : Int) (lo : 1 - (w : Int) ≤ d) (hi : d ≤ (w : Int) - 1) :
      (xs.map (fun z => u z * z^d)).sum = (xs.map (fun z => v z * z^d)).sum := by
    have e : (xs.map (fun z => (u z - v z) * z^d)).sum =
        (xs.map (fun z => u z * z^d)).sum + (-1 : F) * (xs.map (fun z => v z * z^d)).sum := by
      rw [← sum_linear]
      apply congrArg List.sum
      apply List.map_congr_left
      intro z _
      grind
    rw [vanish d lo hi] at e
    grind
  have mass : (xs.map u).sum = (xs.map v).sum := by
    simpa only [Field.zpow_zero, Semiring.mul_one] using equal 0 (by omega) (by omega)
  refine ⟨mass, total_one xs u nz, total_one xs v (mass ▸ nz), ?_⟩
  intro d lo hi
  rw [normalized_sum, normalized_sum, mass, equal d lo hi]

end SupportInterpolation
