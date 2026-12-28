import Std

/-! Conditional means for finite sampling with replacement. A state may
record the whole history. Each entry in the nonempty list of successors
is equally likely, with repetitions counted separately. -/

namespace LatticeFiltration.ConditionalOverlap

variable {S : Type}

structure Kernel (S : Type) where
  draw : S → List S
  live : ∀ x, 0 < (draw x).length

namespace Kernel

variable (K : Kernel S)

def step (f : S → Rat) (x : S) : Rat :=
  ((K.draw x).map f).sum / (K.draw x).length

def expect : Nat → (S → Rat) → S → Rat
  | 0, f => f
  | k+1, f => K.step (expect k f)

private theorem step_mul (f : S → Rat) (x : S) :
    K.step f x * (K.draw x).length = ((K.draw x).map f).sum := by
  have pos : 0 < ((K.draw x).length : Rat) := Rat.natCast_pos.mpr (K.live x)
  exact Rat.div_mul_cancel (by grind)

private theorem step_affine (f : S → Rat) (x : S) (a b : Rat) :
    K.step (fun y => a * f y + b) x = a * K.step f x + b := by
  have aux (xs : List S) :
      (xs.map fun y => a * f y + b).sum = a * (xs.map f).sum + b * xs.length := by
    induction xs with
    | nil => simp [Rat.add_zero]
    | cons y ys ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
        List.length_cons, Rat.natCast_add]
      grind
  have pos : 0 < ((K.draw x).length : Rat) := Rat.natCast_pos.mpr (K.live x)
  have ne : ((K.draw x).length : Rat) ≠ 0 := by grind
  rw [← Rat.mul_div_cancel (a := a * K.step f x + b) ne, Rat.add_mul, Rat.mul_assoc,
    step_mul, step, aux]

private theorem step_mono {f g : S → Rat} (h : ∀ y, f y ≤ g y) (x : S) :
    K.step f x ≤ K.step g x := by
  have aux (xs : List S) : (xs.map f).sum ≤ (xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have := h y
      grind
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (K.live x))
  rw [step_mul, step_mul]
  exact aux _

theorem affine (f : S → Rat) (x : S) (a b : Rat) (k : Nat) :
    K.expect k (fun y => a * f y + b) x = a * K.expect k f x + b := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [expect, expect, funext ih, step_affine]

theorem mono {f g : S → Rat} (h : ∀ y, f y ≤ g y) (x : S) (k : Nat) :
    K.expect k f x ≤ K.expect k g x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih => exact K.step_mono ih x

/-- Average the conditional means at all histories of length k. -/
theorem tower (f : S → Rat) (k : Nat) :
    K.expect (k+1) f = K.expect k (K.step f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [expect, ih]; rfl

/-- Local monotonicity handles states already below the threshold.
Here a is the gain rate and 1 - a ≤ c ≤ 1. Iteration also needs 0 ≤ c. -/
theorem conditional {f : S → Rat} {a c p : Rat}
    (hc : 1 - a ≤ c) (hc' : c ≤ 1) (x : S)
    (stay : K.step f x ≤ f x)
    (gain : a * (f x - p) ≤ f x - K.step f x) :
    K.step f x ≤ c * f x + (1 - c) * p := by
  rcases Rat.le_total (a := p) (b := f x) with h | h
  · have := Rat.mul_nonneg (show 0 ≤ c - (1 - a) by grind) (show 0 ≤ f x - p by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1 - c by grind) (show 0 ≤ p - f x by grind)
    grind

theorem geometric {f : S → Rat} {c p : Rat} (hc : 0 ≤ c)
    (h : ∀ x, K.step f x ≤ c * f x + (1 - c) * p) (x : S) (k : Nat) :
    K.expect k f x ≤ p + c ^ k * (f x - p) := by
  induction k with
  | zero => rw [expect, Rat.pow_zero]; grind
  | succ k ih =>
    rw [tower, Rat.pow_succ]
    have avg := K.mono h x k
    rw [affine] at avg
    have := Rat.mul_le_mul_of_nonneg_left ih hc
    grind

/-- A rational form of the square-root tangent bound. It suffices to
supply this inequality for all positive rational u. -/
def Tangent (f : S → Rat) (a p : Rat) : Prop :=
  ∀ x u, 0 < u → u * K.step f x ≤
    ((1 - 2*a) * u + a*p) * f x + a*p*u*u

private theorem sq_nonneg (z : Rat) : 0 ≤ z*z := by
  rcases Rat.le_total (a := 0) (b := z) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ -z by grind)
    grind

/-- A sufficient local condition, with a supplied nonnegative upper
bound p on the error coefficient. A square root need not be computed. -/
theorem tangent_of_gain {f : S → Rat} {a p : Rat} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h : ∀ x, ∃ t : Rat, t*t ≤ f x ∧ 2*a*(f x - p*t) ≤ f x - K.step f x) :
    K.Tangent f a p := by
  intro x u hu
  obtain ⟨t, hsq, gain⟩ := h x
  have bound : 2*u*t ≤ f x + u*u := by
    have := sq_nonneg (u-t)
    grind
  have := Rat.mul_le_mul_of_nonneg_left bound (Rat.mul_nonneg ha hp)
  have := Rat.mul_le_mul_of_nonneg_left gain (Rat.le_of_lt hu)
  grind

private theorem next_square {f : S → Rat} {a p u : Rat} (ha : 0 ≤ a)
    (rate : 2*a ≤ 1) (hp : 0 < p) (hu : 0 < u) (h : K.Tangent f a p)
    (x : S) (k : Nat) (old : K.expect k f x ≤ u*u) :
    K.expect (k+1) f x ≤ (u - a*(u-p)) * (u - a*(u-p)) := by
  let c := (1 - 2*a)*u + a*p
  have hc : 0 ≤ c := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - 2*a by grind) (Rat.le_of_lt hu)
    have := Rat.mul_nonneg ha (Rat.le_of_lt hp)
    unfold c
    grind
  have avg := K.mono (f := fun y => u * K.step f y + 0)
    (g := fun y => c * f y + a*p*u*u) (fun y => by rw [Rat.add_zero]; exact h y u hu) x k
  rw [affine, affine, Rat.add_zero] at avg
  rw [tower]
  apply Rat.le_of_mul_le_mul_left _ hu
  refine Rat.le_trans avg (Rat.le_trans (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_left old hc)) ?_)
  have sq := sq_nonneg (a*(u-p))
  have := Rat.mul_nonneg (Rat.le_of_lt hu) sq
  unfold c
  grind

/-- Iterate the conditional estimate without interchanging an average
and a square root. If f x ≤ 1 and p ≤ 1 then d = 1 - p works. -/
theorem square_bound {f : S → Rat} {a p d : Rat}
    (ha : 0 ≤ a) (rate : 2*a ≤ 1) (hp : 0 < p) (hd : 0 ≤ d)
    (h : K.Tangent f a p) (x : S) (start : f x ≤ (p+d)*(p+d)) (k : Nat) :
    K.expect k f x ≤ (p + (1-a)^k*d) * (p + (1-a)^k*d) := by
  induction k with
  | zero => rw [expect, Rat.pow_zero, Rat.one_mul]; exact start
  | succ k ih =>
    have hu : 0 < p + (1-a)^k*d := by
      have := Rat.mul_nonneg (Rat.pow_nonneg (n := k) (show 0 ≤ 1-a by grind)) hd
      grind
    have next := K.next_square ha rate hp hu h x k ih
    rw [Rat.pow_succ]
    grind

/-- Paths follow listed successors, starting at x. -/
def Reaches : Nat → S → S → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z ∈ K.draw x, Reaches k z y

private theorem exists_le_step (f : S → Rat) (x : S) :
    ∃ z ∈ K.draw x, f z ≤ K.step f x := by
  apply Classical.byContradiction
  intro h
  let m := K.step f x
  have lower (y : S) (hy : y ∈ K.draw x) : m < f y :=
    Rat.not_le.mp (fun bad => h ⟨y, hy, bad⟩)
  have aux (xs : List S) (sub : ∀ y ∈ xs, m < f y) :
      m * xs.length ≤ (xs.map f).sum ∧
      (0 < xs.length → m * xs.length < (xs.map f).sum) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      have tail := (ih fun z hz => sub z (List.mem_cons_of_mem _ hz)).1
      have head := sub y (by simp)
      rw [List.length_cons, Rat.natCast_add, List.map_cons, List.sum_cons]
      grind
  have lt := (aux _ lower).2 (K.live x)
  exact Rat.lt_irrefl (by rw [← K.step_mul] at lt; exact lt)

/-- Some reachable state does at least as well as the final mean. -/
theorem exists_le_expect (f : S → Rat) (x : S) (k : Nat) :
    ∃ y, K.Reaches k x y ∧ f y ≤ K.expect k f x := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl, Rat.le_refl⟩
  | succ k ih =>
    obtain ⟨z, hz, le⟩ := K.exists_le_step (K.expect k f) x
    obtain ⟨y, hy, good⟩ := ih z
    exact ⟨y, ⟨z, hz, hy⟩, Rat.le_trans good le⟩

end Kernel

end LatticeFiltration.ConditionalOverlap
