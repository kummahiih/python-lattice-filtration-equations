import LatticeFiltration.PlanarConorms

/-!
CCXIX. Vertical comparison at one horizontal point. Clear the three
squared distances a, b, H together. Write z = 2 H s with 0 ≤ s ≤ 1.
The costs below have an additional factor 4 H. Further common scaling
allows any rational height. The role of horizontal geometry in these
comparisons is entirely in the sequence f of squared distances.
-/

namespace LatticeFiltration.LayerCrossing

open PlanarConorms
open PlanarMoments (Primitive)

variable {p q r H R a b z : Int}

/-- The sum of the conorms controls four times the squared radius.
In a reduced chart semistability makes this sum at most twice the
square root of the determinant. Equality in the second bound forces
the square. -/
theorem semistable_bound (hr : 0 ≤ r) (hp : r ≤ p) (hq : p ≤ q)
    (hd : 0 < disc p q r) (semistable : disc p q r ≤ (p+r)^2) :
    worst p q r ≤ (p+q+r)*disc p q r ∧
    (p+q+r)^2 ≤ 4*disc p q r ∧
    ((p+q+r)^2 = 4*disc p q r ↔ r = 0 ∧ p = q) := by
  have hp' : 0 < p := by
    by_cases h : p = 0
    · have h' : r = 0 := by omega
      simp [disc, h, h'] at hd
    omega
  have pr := Int.mul_nonneg (show 0 ≤ p by omega) hr
  have pqr := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ p by omega)
    (show 0 ≤ q by omega)) hr
  have e : (p+q+r)*disc p q r - worst p q r = p*q*r := by
    unfold disc worst
    grind
  have e' : (p+r)*q + p*r = disc p q r := by unfold disc; grind
  have upper : q ≤ p+r := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < p+r by omega)
    rw [show (p+r)*(p+r) = (p+r)^2 by grind]
    omega
  have t := Int.mul_nonneg (show 0 ≤ r-(p+r-q) by omega)
    (show 0 ≤ r+(p+r-q) by omega)
  have v := Int.mul_nonneg (show 0 ≤ p-r by omega) hr
  have gap : 4*disc p q r-(p+q+r)^2 =
      3*(p*r)+(p-r)*r+(r-(p+r-q))*(r+(p+r-q)) := by unfold disc; grind
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro eq
    have := Int.mul_eq_zero.mp (show p*r = 0 by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    unfold disc
    grind

/-- Under strict slope separation, even twice the squared radius
is strictly smaller than the squared layer spacing. -/
theorem canonical_bound (hr : 0 ≤ r) (hp : r ≤ p) (hq : p ≤ q)
    (hd : 0 < disc p q r) (semistable : disc p q r ≤ (p+r)^2)
    (hH : 0 < H) (strict : disc p q r < H^2) :
    worst p q r < 2*H*disc p q r := by
  obtain ⟨w,s,_⟩ := semistable_bound hr hp hq hd semistable
  have small : p+q+r < 2*H := by
    by_cases h : p+q+r < 2*H
    · exact h
    have := Int.mul_nonneg (show 0 ≤ p+q+r-2*H by omega)
      (show 0 ≤ p+q+r+2*H by omega)
    have e : (p+q+r-2*H)*(p+q+r+2*H) = (p+q+r)^2 - 4*H^2 := by grind
    omega
  exact Int.lt_of_le_of_lt w (Int.mul_lt_mul_of_pos_right small hd)

def cost (f : Int → Int) (H z k : Int) := 4*H*f k+(z-2*H*k)^2

def adjacent (f : Int → Int) (H z : Int) :=
  min (cost f H z 0) (cost f H z 1)

def Redundant (f : Int → Int) (H : Int) :=
  ∀ z, 0 ≤ z → z ≤ 2*H → ∀ k, adjacent f H z ≤ cost f H z k

variable {f : Int → Int}

theorem cost_scale (f : Int → Int) (H z k d : Int) :
    cost (fun i => d*f i) (d*H) (d*z) k = d^2 * cost f H z k := by
  unfold cost
  grind

/-- An omitted layer loses ground compared with either kept layer as
we move away from its nearer endpoint. -/
private theorem move (hH : 0 < H) {k j w : Int}
    (dir : 0 ≤ (j-k)*(z-w)) (win : cost f H w j ≤ cost f H w k) :
    cost f H z j ≤ cost f H z k := by
  have := Int.mul_nonneg (show 0 ≤ 4*H by omega) dir
  have eq : cost f H z k - cost f H z j =
      cost f H w k - cost f H w j + 4*H*((j-k)*(z-w)) := by
    unfold cost
    grind
  omega

theorem endpoints_iff (hH : 0 < H) :
    Redundant f H ↔
      (∀ k, k < 0 → adjacent f H 0 ≤ cost f H 0 k) ∧
      (∀ k, 1 < k → adjacent f H (2*H) ≤ cost f H (2*H) k) := by
  constructor
  · intro h
    exact ⟨fun k _ => h 0 (by omega) (by omega) k,
      fun k _ => h (2*H) (by omega) (by omega) k⟩
  rintro ⟨lo,hi⟩ z hz hu k
  unfold adjacent at *
  by_cases hk : k < 0
  · have s := lo k hk
    by_cases cmp : cost f H 0 0 ≤ cost f H 0 1
    · have := move (f := f) (j := 0) (k := k) (w := 0) (z := z) hH
        (Int.mul_nonneg (by omega) (by omega)) (by omega)
      omega
    · have := move (f := f) (j := 1) (k := k) (w := 0) (z := z) hH
        (Int.mul_nonneg (by omega) (by omega)) (by omega)
      omega
  by_cases hk' : 1 < k
  · have s := hi k hk'
    have dir (j : Int) (hj : j ≤ 1) : 0 ≤ (j-k)*(z-2*H) := by
      rw [show (j-k)*(z-2*H) = (k-j)*(2*H-z) by grind]
      exact Int.mul_nonneg (by omega) (by omega)
    by_cases cmp : cost f H (2*H) 0 ≤ cost f H (2*H) 1
    · have := move (f := f) hH (dir 0 (by omega)) (by omega)
      omega
    · have := move (f := f) hH (dir 1 (by omega)) (by omega)
      omega
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega

/-- Every step changes horizontal squared distance by at most H.
For a translation this is a uniform torus bound on the first difference. -/
def Steps (f : Int → Int) (H : Int) :=
  ∀ k, f k - f (k+1) ≤ H ∧ f (k+1) - f k ≤ H

theorem steps_of_radius (bounds : ∀ k, 0 ≤ f k ∧ f k ≤ H) : Steps f H := by
  intro k
  have := bounds k
  have := bounds (k+1)
  omega

private theorem telescoping (h : Steps f H) (j : Int) (n : Nat) :
    f j - f (j-n) ≤ H*n ∧ f j - f (j+n) ≤ H*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l := (h (j-(n+1 : Nat))).2
    rw [show j-↑(n+1 : Nat)+1 = j-↑n by omega] at l
    have u := (h (j+n)).1
    rw [show j+↑n+1 = j+↑(n+1 : Nat) by omega] at u
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [Int.natCast_succ] at l u
    omega

private theorem endpoint (hH : 0 < H) (h : Steps f H) (j k : Int) :
    cost f H (2*H*j) j ≤ cost f H (2*H*j) k := by
  let n := (k-j).natAbs
  have signs : k = j-↑n ∨ k = j+↑n := by unfold n; omega
  have dist : f j - f k ≤ H*↑n := by
    have ⟨l,u⟩ := telescoping h j n
    rcases signs with e|e
    · rw [e]; exact l
    · rw [e]; exact u
  have sq : ↑n ≤ (j-k)^2 := by
    have e : (j-k)^2 = (n : Int)*(n : Int) := by
      rcases signs with e|e <;> rw [e] <;> grind
    rw [e]
    by_cases hz : n = 0
    · simp [hz]
    have := Int.mul_nonneg (show 0 ≤ (n : Int)-1 by omega) (show 0 ≤ (n : Int) by omega)
    rw [Int.sub_mul, Int.one_mul] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left sq (show 0 ≤ H by omega)
  have hn := Int.mul_nonneg (show 0 ≤ 4*H by omega)
    (show 0 ≤ H*(j-k)^2-(f j-f k) by omega)
  have eq : cost f H (2*H*j) k - cost f H (2*H*j) j =
      4*H*(H*(j-k)^2-(f j-f k)) := by unfold cost; grind
  omega

theorem all_layers (hH : 0 < H) (h : Steps f H) : Redundant f H := by
  apply (endpoints_iff hH).mpr
  unfold adjacent
  constructor
  · intro k _
    have := endpoint hH h 0 k
    rw [Int.mul_zero] at this
    omega
  · intro k _
    have := endpoint hH h 1 k
    rw [Int.mul_one] at this
    omega

/-! ## The crossing and the covering deficit -/

def branch (H a z : Int) := 4*H*a+z^2

def crossing (H a b : Int) := H+b-a

/-- Four times H times the squared covering cost of a vertical fiber. -/
def peak (H a b : Int) := H^2+2*H*(a+b)+(a-b)^2

def Inside (H a b : Int) := a-b ≤ H ∧ b-a ≤ H

theorem crossing_inside : Inside H a b ↔ 0 ≤ crossing H a b ∧ crossing H a b ≤ 2*H := by
  unfold Inside crossing
  omega

theorem crossing_iff (hH : 0 < H) :
    branch H a z ≤ branch H b (2*H-z) ↔ z ≤ crossing H a b := by
  have eq : branch H a z - branch H b (2*H-z) = 4*H*z - 4*H*crossing H a b := by
    unfold branch crossing
    grind
  constructor
  · intro _
    apply Int.le_of_mul_le_mul_left _ (show 0 < 4*H by omega)
    omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 4*H by omega)
    omega

theorem at_crossing (H a b : Int) :
    branch H a (crossing H a b) = peak H a b ∧
    branch H b (2*H-crossing H a b) = peak H a b := by
  unfold branch crossing peak
  constructor <;> grind

private theorem increasing {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    branch H a x ≤ branch H a y := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  have e : branch H a y - branch H a x = (y-x)*(y+x) := by unfold branch; grind
  omega

theorem adjacent_eq (f : Int → Int) (H z : Int) :
    adjacent f H z = min (branch H (f 0) z) (branch H (f 1) (2*H-z)) := by
  unfold adjacent cost branch
  rw [Int.mul_zero, Int.sub_zero, Int.mul_one,
    show (z-2*H)^2 = (2*H-z)^2 by grind]

/-- For an attachment killed by two, every horizontal cost occurs
in a retained layer. No relation between the two costs is needed. -/
theorem binary_layers (hH : 0 < H) (two : ∀ i, f i = f 0 ∨ f i = f 1) :
    Redundant f H := by
  intro z hz hu k
  rw [adjacent_eq]
  by_cases h : k = 0 ∨ k = 1
  · rcases h with rfl|rfl <;> rw [← adjacent_eq] <;> unfold adjacent <;> omega
  have far : 2*H ≤ z-2*H*k ∨ 2*H ≤ 2*H*k-z := by
    by_cases hk : k < 0
    · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
        (show 0 ≤ 2*H by omega)
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega)
        (show 0 ≤ 2*H by omega)
      omega
  have bound : branch H (f k) (2*H) ≤ cost f H z k := by
    rcases far with lo|hi
    · exact increasing (by omega) lo
    · have t := increasing (a := f k) (H := H) (by omega) hi
      unfold cost
      rw [show (z-2*H*k)^2 = (2*H*k-z)^2 by grind]
      exact t
  rcases two k with e|e
  · rw [e] at bound
    have := Int.le_trans (increasing hz hu) bound
    omega
  · rw [e] at bound
    have := Int.le_trans (increasing (show 0 ≤ 2*H-z by omega) (by omega)) bound
    omega

private theorem half_bound (hH : 0 < H) (ha : a ≤ R) (hz : 0 ≤ z) (hu : z ≤ H) :
    branch H a z ≤ H^2+4*H*R ∧
    (branch H a z = H^2+4*H*R → z = H ∧ a = R) := by
  have t := Int.mul_nonneg (show 0 ≤ 4*H by omega) (show 0 ≤ R-a by omega)
  have v := Int.mul_nonneg (show 0 ≤ H-z by omega) (show 0 ≤ H+z by omega)
  have e : H^2+4*H*R - branch H a z = 4*H*(R-a)+(H-z)*(H+z) := by
    unfold branch
    grind
  refine ⟨by omega, fun _ => ?_⟩
  have := Int.mul_eq_zero.mp (show 4*H*(R-a) = 0 by omega)
  have := Int.mul_eq_zero.mp (show (H-z)*(H+z) = 0 by omega)
  omega

/-- Even if the crossing is outside the slab, the adjacent product
bound can be tight only at the midpoint and two simultaneous maxima. -/
theorem product_limit (hH : 0 < H) (ha : f 0 ≤ R) (hb : f 1 ≤ R)
    (hz : 0 ≤ z) (hu : z ≤ 2*H) :
    adjacent f H z ≤ H^2+4*H*R ∧
    (adjacent f H z = H^2+4*H*R ↔ z = H ∧ f 0 = R ∧ f 1 = R) := by
  rw [adjacent_eq]
  have first : min (branch H (f 0) z) (branch H (f 1) (2*H-z)) ≤ H^2+4*H*R ∧
      (min (branch H (f 0) z) (branch H (f 1) (2*H-z)) = H^2+4*H*R → z = H) := by
    by_cases h : z ≤ H
    · have := half_bound hH ha hz h
      omega
    · have := half_bound hH hb (show 0 ≤ 2*H-z by omega) (by omega)
      omega
  refine ⟨first.1, ?_⟩
  constructor
  · intro eq
    have zH := first.2 eq
    have := half_bound hH ha hz (by omega)
    have := half_bound hH hb (show 0 ≤ 2*H-z by omega) (by omega)
    omega
  · rintro ⟨rfl,a,b⟩
    rw [a,b,show 2*z-z = z by omega]
    unfold branch
    omega

/-- At the crossing every layer costs at least the displayed value.
Layer 0 realizes it. At every height some layer costs at most this much. -/
theorem fiber_max (hH : 0 < H) (h : Steps f H) :
    let w := crossing H (f 0) (f 1)
    let m := peak H (f 0) (f 1)
    0 ≤ w ∧ w ≤ 2*H ∧ cost f H w 0 = m ∧
      (∀ k, m ≤ cost f H w k) ∧
      ∀ z, 0 ≤ z → z ≤ 2*H → ∃ k, cost f H z k ≤ m := by
  have h₀ : Inside H (f 0) (f 1) := h 0
  obtain ⟨hl,hu⟩ := crossing_inside.mp h₀
  obtain ⟨a₀,a₁⟩ := at_crossing H (f 0) (f 1)
  refine ⟨hl, hu, by simpa [cost, branch] using a₀, ?_, ?_⟩
  · intro k
    have t := all_layers hH h _ hl hu k
    rw [adjacent_eq, a₀, a₁] at t
    omega
  · intro z hz hz'
    by_cases c : z ≤ crossing H (f 0) (f 1)
    · refine ⟨0, ?_⟩
      have := Int.le_trans (increasing hz c) (Int.le_of_eq a₀)
      simpa [cost, branch] using this
    · refine ⟨1, ?_⟩
      have := Int.le_trans (increasing (show 0 ≤ 2*H-z by omega)
        (show 2*H-z ≤ 2*H-crossing H (f 0) (f 1) by omega)) (Int.le_of_eq a₁)
      rw [cost, Int.mul_one, show (z-2*H)^2 = (2*H-z)^2 by grind]
      exact this

/-- Under the crossing hypothesis the product deficit is at least
one quarter of the sum of the two horizontal deficits, after undoing 4H.
No upper bound on the horizontal radius relative to H is needed. -/
theorem product_gap (hH : 0 < H) (hi : Inside H a b) (ha : a ≤ R) (hb : b ≤ R) :
    H*(2*R-a-b) ≤ H^2+4*H*R - peak H a b ∧
    peak H a b ≤ H^2+4*H*R ∧
    (peak H a b = H^2+4*H*R ↔ a = R ∧ b = R) := by
  unfold Inside at hi
  have u := Int.mul_nonneg (show 0 ≤ R-a by omega) (show 0 ≤ H+a-b by omega)
  have v := Int.mul_nonneg (show 0 ≤ R-b by omega) (show 0 ≤ H+b-a by omega)
  have w := Int.mul_nonneg (show 0 ≤ H by omega) (show 0 ≤ 2*R-a-b by omega)
  have gap : H^2+4*H*R - peak H a b =
      H*(2*R-a-b)+(R-a)*(H+a-b)+(R-b)*(H+b-a) := by unfold peak; grind
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro eq
    have := Int.mul_eq_zero.mp (show H*(2*R-a-b) = 0 by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    unfold peak
    grind

/-! ## Vertical integration and finite weighted sums -/

/-- Three times a primitive in z of the cleared branch. -/
def primitive (H a : Int) : Primitive := ⟨12*H*a, 0, 1, 0⟩

theorem derivative (H a z : Int) :
    (primitive H a).deriv z = 3*branch H a z := by
  simp only [primitive, Primitive.deriv, branch]
  grind

/-- The upper part uses the inward variable 2H−z. Thus these are two
integrals from zero. Divide by 3 (primitive), 4H (cost) and 2H (length). -/
def integral (H a b : Int) :=
  (primitive H a).eval (crossing H a b) +
  (primitive H b).eval (2*H-crossing H a b)

theorem integrated (H a b : Int) :
    integral H a b = 12*H^2*(a+b)+2*H^3-6*H*(a-b)^2 := by
  simp only [integral, primitive, Primitive.eval, crossing]
  grind

/-- If the switch is placed at w, completing the square gives the
exact excess over the unrestricted primitive formula. -/
theorem switch_excess (H a b w : Int) :
    (primitive H a).eval w + (primitive H b).eval (2*H-w) =
      integral H a b + 6*H*(w-crossing H a b)^2 := by
  rw [integrated]
  simp only [primitive, Primitive.eval, crossing]
  grind

def clip (H a b : Int) := max 0 (min (2*H) (crossing H a b))

/-- The clamped switch always selects a cheapest adjacent layer on
each open side. The two branches need not tie at a clamped endpoint. -/
theorem clipped_branches (hH : 0 < H) :
    let w := clip H a b
    0 ≤ w ∧ w ≤ 2*H ∧
    (∀ z, 0 ≤ z → z < w → branch H a z ≤ branch H b (2*H-z)) ∧
    (∀ z, w < z → z ≤ 2*H → branch H b (2*H-z) ≤ branch H a z) := by
  unfold clip
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro z _ _
    exact (crossing_iff hH).mpr (by omega)
  · intro z _ _
    have := (crossing_iff (z := z) (a := a) (b := b) hH)
    omega

theorem clipped_excess (hH : 0 < H) (a b : Int) :
    let w := clip H a b
    (primitive H a).eval w + (primitive H b).eval (2*H-w) =
      integral H a b + 6*H*(max 0 (max (a-b) (b-a) - H))^2 := by
  dsimp only
  rw [switch_excess]
  have e : (clip H a b-crossing H a b)^2 = (max 0 (max (a-b) (b-a) - H))^2 := by
    have signs : clip H a b-crossing H a b = max 0 (max (a-b) (b-a) - H) ∨
        clip H a b-crossing H a b = -(max 0 (max (a-b) (b-a) - H)) := by
      unfold clip crossing
      omega
    rcases signs with h|h <;> rw [h] <;> grind
  rw [e]

theorem integral_scale (H a b m : Int) :
    integral (m*H) (m*a) (m*b) = m^3 * integral H a b ∧
    peak (m*H) (m*a) (m*b) = m^2 * peak H a b := by
  rw [integrated, integrated]
  unfold peak
  constructor <;> grind

structure Sample where
  weight : Int
  left : Int
  right : Int

def total (xs : List Sample) (g : Int → Int → Int) :=
  (xs.map (fun x => x.weight * g x.left x.right)).sum

def error (xs : List Sample) := total xs (fun x y => (x-y)^2)

theorem correlation (xs : List Sample) :
    error xs = total xs (fun x _ => x^2) + total xs (fun _ y => y^2)
      - 2*total xs (fun x y => x*y) := by
  unfold error total
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    grind

theorem correction (H : Int) (xs : List Sample) :
    total xs (integral H) =
      12*H^2*(total xs (fun x _ => x) + total xs (fun _ y => y))
      + 2*H^3*total xs (fun _ _ => 1) - 6*H*error xs := by
  unfold error total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, integrated]
    grind

theorem error_zero (xs : List Sample) (positive : ∀ x ∈ xs, 0 < x.weight) :
    0 ≤ error xs ∧ (error xs = 0 ↔ ∀ x ∈ xs, x.left = x.right) := by
  induction xs with
  | nil => simp [error, total]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at positive ⊢
    obtain ⟨hn,hz⟩ := ih positive.2
    have e : error (x::xs) = x.weight*(x.left-x.right)^2+error xs := by
      simp [error, total]
    have s : 0 ≤ (x.left-x.right)^2 := by
      by_cases h : x.left ≤ x.right
      · rw [show (x.left-x.right)^2 = (x.right-x.left)*(x.right-x.left) by grind]
        exact Int.mul_nonneg (by omega) (by omega)
      · rw [show (x.left-x.right)^2 = (x.left-x.right)*(x.left-x.right) by grind]
        exact Int.mul_nonneg (by omega) (by omega)
    have w := Int.mul_nonneg (Int.le_of_lt positive.1) s
    refine ⟨by omega, ?_⟩
    constructor
    · intro he
      have h := Int.mul_eq_zero.mp (show x.weight*(x.left-x.right)^2 = 0 by omega)
      rw [show (x.left-x.right)^2 = (x.left-x.right)*(x.left-x.right) by grind,
        Int.mul_eq_zero] at h
      exact ⟨by omega, hz.mp (by omega)⟩
    · rintro ⟨h,h'⟩
      rw [e, h, hz.mpr h']
      simp

/-- For quadrature lists with equal marginal first moments, the two
product terms become 24 H² times the first moment and 2 H³ times mass. -/
theorem product_mean (hH : 0 < H) (xs : List Sample)
    (positive : ∀ x ∈ xs, 0 < x.weight)
    (balance : total xs (fun x _ => x) = total xs (fun _ y => y)) :
    total xs (integral H) =
        24*H^2*total xs (fun x _ => x)+2*H^3*total xs (fun _ _ => 1) ↔
      ∀ x ∈ xs, x.left = x.right := by
  rw [correction, ← balance, ← (error_zero xs positive).2]
  have e : 12*H^2*(total xs (fun x _ => x) + total xs (fun x _ => x)) =
      24*H^2*total xs (fun x _ => x) := by grind
  rw [e]
  constructor
  · intro _
    have := Int.mul_eq_zero.mp (show 6*H*error xs = 0 by omega)
    omega
  · intro h
    simp [h]

end LatticeFiltration.LayerCrossing
