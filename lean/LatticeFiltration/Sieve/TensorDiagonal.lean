import Std.Tactic

/-!
CCXIII. The image of jump tensors when all factors read the same event.
Signals are functions of the untruncated valuation class. Products are
pointwise. The common constant is 1, the negative of the fractional jump.
-/
namespace Sieve.TensorDiagonal

abbrev Signal := Nat → Int
abbrev Family := Signal → Prop

def tail (j i : Nat) : Int := if j ≤ i then 1 else 0
def cell (j i : Nat) : Int := if i = j then 1 else 0
def jump (j i : Nat) : Int := if i < j then 0 else if i = j then 1 else -1
def mul (x y : Signal) : Signal := fun i => x i * y i

/-- Finite integer linear combinations, with no division allowed. -/
inductive Span (P : Family) : Family where
  | gen {x} : P x → Span P x
  | zero : Span P (fun _ => 0)
  | add {x y} : Span P x → Span P y → Span P (fun i => x i + y i)
  | scale {x} (c : Int) : Span P x → Span P (fun i => c * x i)

def base (d : Nat) (x : Signal) : Prop :=
  x = tail 0 ∨ ∃ j < d, x = jump j

def expanded (d e : Nat) (x : Signal) : Prop :=
  base d x ∨ ∃ j < e, x = tail j

def normal (d b : Nat) (x : Signal) : Prop :=
  (∃ j < b, x = cell j) ∨ x = tail b ∨ ∃ j, b ≤ j ∧ j < d ∧ x = jump j

def products (P Q : Family) (z : Signal) : Prop :=
  ∃ x y, P x ∧ Q y ∧ z = mul x y

/-- Restrict an integral tensor to the diagonal of the event set. -/
def combine (P : Family) (d : Nat) : Family :=
  Span (products P (Span (base d)))

variable {P Q R : Family} {x y : Signal}

private theorem lift_span (h : ∀ a, P a → Span Q a) (hx : Span P x) : Span Q x := by
  induction hx with
  | gen hp => exact h _ hp
  | zero => exact .zero
  | add _ _ u v => exact .add u v
  | scale c _ u => exact .scale c u

private theorem mul_eq (a b : Signal) : mul a b = fun i => a i * b i := rfl

private theorem distribute (h : ∀ a, P a → ∀ b, Q b → Span R (mul a b))
    (hx : Span P x) (hy : Span Q y) : Span R (mul x y) := by
  induction hx with
  | @gen a ha =>
    induction hy with
    | gen hb => exact h a ha _ hb
    | zero => simpa [mul_eq] using (Span.zero (P := R))
    | add _ _ u v => simpa only [mul_eq, Int.mul_add] using Span.add u v
    | scale c _ u =>
      simpa only [mul_eq, Int.mul_left_comm _ c] using Span.scale c u
  | zero => simpa [mul_eq] using (Span.zero (P := R))
  | add _ _ u v => simpa only [mul_eq, Int.add_mul] using Span.add u v
  | scale c _ u => simpa only [mul_eq, Int.mul_assoc] using Span.scale c u

private theorem keep (d : Nat) (hx : P x) : combine P d x := by
  exact .gen ⟨x, tail 0, hx, .gen (Or.inl rfl), by funext i; simp [mul, tail]⟩

private theorem square (j : Nat) : mul (jump j) (jump j) = tail j := by
  funext i
  simp only [mul, jump, tail]
  by_cases a : i < j
  · have b : ¬j ≤ i := by omega
    simp [a, b]
  · have b : j ≤ i := by omega
    by_cases h : i = j <;> simp [a, b, h]

private theorem jumps_lt {j k : Nat} (h : j < k) :
    mul (jump j) (jump k) = fun i => -1 * jump k i := by
  funext i
  by_cases a : i < k
  · simp [mul, jump, a]
  · have b : ¬ i < j := by omega
    have c : i ≠ j := by omega
    simp [mul, jump, a, b, c]

private theorem mixed (j k : Nat) :
    mul (tail j) (jump k) =
    if j ≤ k then jump k else fun i => -1 * tail j i := by
  funext i
  simp only [mul, jump, tail]
  by_cases a : j ≤ k
  · rw [ite_eq_left a]
    by_cases b : j ≤ i
    · simp [b, jump]
    · have h : i < k := by omega
      simp [h, b, jump]
  · rw [ite_eq_right a]
    by_cases b : j ≤ i
    · have h : ¬ i < k := by omega
      have ne : i ≠ k := by omega
      simp [h, ne, b]
    · simp [b]

private theorem multiply_jump {d e j k : Nat} (hle : e ≤ d)
    (hj : j < d) (hk : k < e) : Span (expanded d e) (mul (jump j) (jump k)) := by
  by_cases h : j < k
  · rw [jumps_lt h]
    exact .scale (-1) (.gen (Or.inl (Or.inr ⟨k, by omega, rfl⟩)))
  by_cases h' : k < j
  · rw [show mul (jump j) (jump k) = mul (jump k) (jump j) by
          funext i; exact Int.mul_comm _ _, jumps_lt h']
    exact .scale (-1) (.gen (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
  have eq : j = k := by omega
  subst j
  rw [square]
  exact .gen (Or.inr ⟨k, hk, rfl⟩)

/-- An additional factor of depth at most e introduces no new directions. -/
theorem stable {d e f : Nat} (he : e ≤ d) (hf : f ≤ e) :
    combine (Span (expanded d e)) f = Span (expanded d e) := by
  funext z
  apply propext
  refine ⟨?_, fun hz => keep f hz⟩
  apply lift_span
  rintro _ ⟨a, b, ha, hb, rfl⟩
  refine distribute ?_ ha hb
  intro u hu v hv
  rcases hv with rfl | ⟨k, hk, rfl⟩
  · rw [show mul u (tail 0) = u by funext i; simp [mul, tail]]
    exact .gen hu
  rcases hu with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · rw [mixed, ite_eq_left (Nat.zero_le k)]
    exact .gen (Or.inl (Or.inr ⟨k, by omega, rfl⟩))
  · exact multiply_jump he hj (by omega)
  · rw [mixed]
    split
    · exact .gen (Or.inl (Or.inr ⟨k, by omega, rfl⟩))
    · exact .scale (-1) (.gen (Or.inr ⟨j, hj, rfl⟩))

theorem two {d e : Nat} (h : e ≤ d) :
    combine (Span (base d)) e = Span (expanded d e) := by
  funext z
  apply propext
  constructor
  · intro hz
    rw [← stable h (Nat.le_refl e)]
    refine lift_span ?_ hz
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact .gen ⟨a, b, lift_span (fun _ hx => .gen (Or.inl hx)) ha, hb, rfl⟩
  · apply lift_span
    rintro _ (hb | ⟨j, hj, rfl⟩)
    · exact keep e (.gen hb)
    · exact .gen ⟨jump j, jump j, .gen (Or.inr ⟨j, by omega, rfl⟩),
        .gen (Or.inr ⟨j, hj, rfl⟩), (square j).symm⟩

private theorem head_in_tail {d b j : Nat} (h : j ≤ b) :
    Span (normal d b) (tail j) := by
  suffices ∀ n k : Nat, k + n = b → Span (normal d b) (tail k) from
    this (b-j) j (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk
    have e : k = b := by omega
    subst k
    exact .gen (Or.inr (Or.inl rfl))
  | succ n ih =>
    intro k hk
    have step : tail k = fun i => cell k i + tail (k+1) i := by
      funext i
      simp only [tail, cell]
      repeat' first | omega | split
    rw [step]
    exact .add (.gen (Or.inl ⟨k, by omega, rfl⟩)) (ih (k+1) (by omega))

theorem normalize (d b : Nat) :
    Span (expanded d (b+1)) = Span (normal d b) := by
  funext z
  apply propext
  constructor
  · apply lift_span
    rintro _ ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact head_in_tail (Nat.zero_le _)
    · by_cases h : b ≤ j
      · exact .gen (Or.inr (Or.inr ⟨j, h, hj, rfl⟩))
      have step : jump j = fun i => cell j i + (-1) * tail (j+1) i := by
        funext i
        simp only [jump, cell, tail]
        repeat' first | omega | split
      rw [step]
      exact .add (.gen (Or.inl ⟨j, by omega, rfl⟩))
        (.scale (-1) (head_in_tail (by omega)))
    · exact head_in_tail (by omega)
  · apply lift_span
    rintro _ (⟨j, hj, rfl⟩ | rfl | ⟨j, _, hj, rfl⟩)
    · have step : cell j = fun i => tail j i + (-1) * tail (j+1) i := by
        funext i
        simp only [tail, cell]
        repeat' first | omega | split
      rw [step]
      exact .add (.gen (Or.inr ⟨j, by omega, rfl⟩))
        (.scale (-1) (.gen (Or.inr ⟨j+1, by omega, rfl⟩)))
    · exact .gen (Or.inr ⟨b, by omega, rfl⟩)
    · exact .gen (Or.inl (Or.inr ⟨j, hj, rfl⟩))

/-- The two largest depths are d and b+1. The image consists of
b free single classes and the remaining tower, starting at class b. -/
theorem diagonal_image {d b : Nat} (h : b+1 ≤ d) (rest : List Nat)
    (small : ∀ f ∈ rest, f ≤ b+1) :
    rest.foldl combine (combine (Span (base d)) (b+1)) = Span (normal d b) := by
  rw [two h, ← normalize]
  induction rest with
  | nil => rfl
  | cons f rest ih =>
    rw [List.foldl_cons, stable h (small f (by simp))]
    exact ih fun g hg => small g (List.mem_cons_of_mem _ hg)

end Sieve.TensorDiagonal
