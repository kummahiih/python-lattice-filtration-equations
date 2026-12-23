import LatticeFiltration.TensorCancellation
import Std.Tactic

/-!
Integer gaps are target scores minus source scores. Each occurrence
may carry its own gap, even if the same mark appears several times.
-/
namespace LatticeFiltration.TensorGapSigns

inductive Mark where
  | forward
  | tie
  | backward
  deriving DecidableEq

def Fits : Mark → Int → Prop
  | .forward, d => 0 < d
  | .tie, d => d = 0
  | .backward, d => d < 0

inductive FitsAll : List Mark → List Int → Prop where
  | nil : FitsAll [] []
  | cons {x : Mark} {xs : List Mark} {d : Int} {ds : List Int} :
      Fits x d → FitsAll xs ds → FitsAll (x :: xs) (d :: ds)

def Realizes (xs : List Mark) (s : Int) : Prop :=
  ∃ ds, FitsAll xs ds ∧ ds.sum = s

theorem FitsAll.length_eq {xs : List Mark} {ds : List Int} (h : FitsAll xs ds) :
    ds.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- In the induction step the tail sum need not be zero. Include its
opposite as a balancing gap when testing which signs occur. -/
theorem FitsAll.balance {xs : List Mark} {ds : List Int} (h : FitsAll xs ds) :
    (Mark.forward ∈ xs ∨ ds.sum < 0) ↔ (Mark.backward ∈ xs ∨ 0 < ds.sum) := by
  induction h with
  | nil => simp
  | @cons x xs d ds fit _ ih =>
    rw [List.sum_cons]
    cases x with
    | tie =>
      change d = 0 at fit
      simpa [fit] using ih
    | forward =>
      change 0 < d at fit
      constructor
      · intro _
        by_cases neg : ds.sum < 0
        · rcases ih.mp (Or.inr neg) with hb | pos
          · exact Or.inl (List.mem_cons.mpr (Or.inr hb))
          · omega
        · exact Or.inr (by omega)
      · exact fun _ => Or.inl (by simp)
    | backward =>
      change d < 0 at fit
      constructor
      · exact fun _ => Or.inl (by simp)
      · intro _
        by_cases pos : 0 < ds.sum
        · rcases ih.mpr (Or.inr pos) with hf | neg
          · exact Or.inl (List.mem_cons.mpr (Or.inr hf))
          · omega
        · exact Or.inr (by omega)

/-- Use the opposite sign's count as the magnitude of each strict gap. -/
def gap (p q : Nat) : Mark → Int
  | .forward => q
  | .tie => 0
  | .backward => -(p : Int)

theorem gap_sum (xs : List Mark) (p q : Nat) :
    (xs.map (gap p q)).sum =
    (xs.count .forward : Int) * (q : Int) - (xs.count .backward : Int) * (p : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases x <;> simp [gap, Int.add_mul] <;> omega

def witness (xs : List Mark) : Mark → Int :=
  gap (xs.count .forward) (xs.count .backward)

theorem witness_sum (xs : List Mark) : (xs.map (witness xs)).sum = 0 := by
  unfold witness
  rw [gap_sum, Int.mul_comm]
  omega

private theorem fits_map (f : Mark → Int) (xs : List Mark) (ok : ∀ x ∈ xs, Fits x (f x)) :
    FitsAll xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (ok x (by simp)) (ih (fun y hy => ok y (List.mem_cons.mpr (Or.inr hy))))

theorem witness_fits (xs : List Mark) (both : Mark.forward ∈ xs ↔ Mark.backward ∈ xs) :
    FitsAll xs (xs.map (witness xs)) := by
  apply fits_map
  intro x hx
  cases x with
  | tie => rfl
  | forward =>
    have h := List.count_pos_iff.mpr (both.mp hx)
    change 0 < (xs.count .backward : Int)
    omega
  | backward =>
    have h := List.count_pos_iff.mpr (both.mpr hx)
    change -(xs.count .forward : Int) < 0
    omega

/-- Either both strict signs appear or every gap is zero. -/
theorem signs_iff (xs : List Mark) :
    Realizes xs 0 ↔ (Mark.forward ∈ xs ↔ Mark.backward ∈ xs) := by
  constructor
  · rintro ⟨ds, fit, zero⟩
    simpa [zero] using fit.balance
  · intro both
    exact ⟨_, witness_fits xs both, witness_sum xs⟩

private theorem all_ne (xs : List Mark) (m : Mark) :
    (∀ i : Fin xs.length, xs.get i ≠ m) ↔ m ∉ xs := by
  constructor
  · intro h hm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact h i hi
  · intro h i hi
    exact h (List.mem_iff_get.mpr ⟨i, hi⟩)

open TensorCancellation in
/-- On the marked positions the two directions of the graph equation
are exactly the zero-sum sign test. Ties have both arrows. -/
theorem error_free_iff (xs : List Mark) :
    let P := fun i : Fin xs.length => xs.get i ≠ Mark.backward
    let N := fun i : Fin xs.length => xs.get i ≠ Mark.forward
    ((∀ i, ¬ errorAt P N i) ∧ (∀ i, ¬ errorAt N P i)) ↔ Realizes xs 0 := by
  intro P N
  have total : ∀ i, P i ∨ N i := by
    intro i
    unfold P N
    cases xs.get i <;> simp
  rw [errors_iff P N total, signs_iff]
  unfold P N
  rw [all_ne, all_ne]
  by_cases hf : Mark.forward ∈ xs <;> by_cases hb : Mark.backward ∈ xs <;> simp [hf, hb]

/-- Apply the sign test to any model whose range is the zero-sum hyperplane. -/
theorem refinement_iff (xs : List Mark) (range : List Int → Prop)
    (complete : ∀ ds : List Int, ds.length = xs.length → (range ds ↔ ds.sum = 0)) :
    (∃ ds, FitsAll xs ds ∧ range ds) ↔ (Mark.forward ∈ xs ↔ Mark.backward ∈ xs) := by
  rw [← signs_iff xs]
  constructor
  · rintro ⟨ds, fit, hr⟩
    exact ⟨ds, fit, (complete ds fit.length_eq).mp hr⟩
  · rintro ⟨ds, fit, zero⟩
    exact ⟨ds, fit, (complete ds fit.length_eq).mpr zero⟩

/-- Extend every word by each of the three possible first marks. -/
def words : Nat → List (List Mark)
  | 0 => [[]]
  | n + 1 =>
    let w := words n
    w.map (List.cons Mark.forward) ++ w.map (List.cons Mark.tie) ++ w.map (List.cons Mark.backward)

/-- Every word of length n appears once and all other words are absent. -/
theorem count_word (n : Nat) (xs : List Mark) :
    (words n).countP (fun ys => decide (ys = xs)) = if xs.length = n then 1 else 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words, Function.comp_def]
    | cons x xs => cases x <;> simp [words, Function.comp_def, ih]

private def hasF (xs : List Mark) := xs.contains .forward
private def hasB (xs : List Mark) := xs.contains .backward

def accepts (xs : List Mark) : Bool := hasF xs == hasB xs

theorem accepts_iff (xs : List Mark) : accepts xs = true ↔ Realizes xs 0 := by
  rw [signs_iff, ← List.contains_iff_mem, ← List.contains_iff_mem]
  change (hasF xs == hasB xs) = true ↔ (hasF xs = true ↔ hasB xs = true)
  cases hasF xs <;> cases hasB xs <;> decide

/-- Track both strict signs separately. A forward prefix accepts exactly
the suffixes with a backward mark, and conversely. -/
private theorem counts (n : Nat) :
    (words n).length = 3^n ∧
    (words n).countP hasF + 2^n = 3^n ∧
    (words n).countP hasB + 2^n = 3^n ∧
    (words n).countP accepts + 2 * 2^n = 3^n + 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ff : hasF ∘ List.cons Mark.forward = fun _ => true := rfl
    have ft : hasF ∘ List.cons Mark.tie = hasF := rfl
    have fb : hasF ∘ List.cons Mark.backward = hasF := rfl
    have bf : hasB ∘ List.cons Mark.forward = hasB := rfl
    have bt : hasB ∘ List.cons Mark.tie = hasB := rfl
    have bb : hasB ∘ List.cons Mark.backward = fun _ => true := rfl
    have af : accepts ∘ List.cons Mark.forward = hasB := by
      funext xs
      change (true == hasB xs) = hasB xs
      cases hasB xs <;> rfl
    have atie : accepts ∘ List.cons Mark.tie = accepts := rfl
    have ab : accepts ∘ List.cons Mark.backward = hasF := by
      funext xs
      change (hasF xs == true) = hasF xs
      cases hasF xs <;> rfl
    simp only [words, List.length_append, List.length_map, List.countP_append,
      List.countP_map, ff, ft, fb, bf, bt, bb, af, atie, ab, List.countP_true, Nat.pow_succ]
    obtain ⟨len, pos, neg, acc⟩ := ih
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem count_accepted (n : Nat) :
    (words n).countP accepts + 2 * (2^n - 1) = 3^n := by
  have h := (counts n).2.2.2
  have pos := Nat.two_pow_pos n
  omega

end LatticeFiltration.TensorGapSigns
