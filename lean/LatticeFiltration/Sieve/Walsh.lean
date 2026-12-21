import Std.Tactic

/-!
Walsh signs on binary words. The mask length determines the dimension.
The complete sum includes the zero word. The punctured sum removes it once.
-/
namespace Sieve.Walsh

abbrev Word := List Bool

/-- All d-bit words, with the all-zero word first. -/
def labels : Nat → List Word
  | 0 => [[]]
  | d+1 => (labels d).map (List.cons false) ++ (labels d).map (List.cons true)

def zeroWord (d : Nat) : Word := List.replicate d false

theorem mem_labels (x : Word) (d : Nat) : x ∈ labels d ↔ x.length = d := by
  induction d generalizing x with
  | zero => simp [labels]
  | succ d ih =>
    cases x with
    | nil => simp [labels]
    | cons b x => cases b <;> simp [labels, ih]

theorem labels_nodup (d : Nat) : (labels d).Nodup := by
  induction d with
  | zero => simp [labels]
  | succ d ih =>
    rw [labels, List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ ih),
      List.pairwise_map.mpr (List.Pairwise.imp ?_ ih), ?_⟩
    · simp
    · simp
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem labels_length (d : Nat) : (labels d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [labels, ih, Nat.pow_succ, Nat.mul_two]

/-- Each position where the mask and word both have a one reverses the sign.
Only words of the mask's length occur in the sums below. -/
def sign : Word → Word → Int
  | a :: m, b :: x => if a && b then -sign m x else sign m x
  | _, _ => 1

theorem sign_zero (m : Word) : sign m (zeroWord m.length) = 1 := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp [sign, zeroWord, List.replicate_succ] at ih ⊢
    exact ih

private theorem sum_neg (f : Word → Int) (xs : List Word) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    omega

/-- A zero mask gives two identical halves at each level. A leading one
makes the second half cancel the first. -/
theorem complete_sum (m : Word) :
    ((labels m.length).map (sign m)).sum =
      if m = zeroWord m.length then (2 : Int)^m.length else 0 := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rw [List.length_cons, labels, List.map_append, List.sum_append,
      List.map_map, List.map_map]
    cases a with
    | false =>
      change (List.map (sign m) (labels m.length)).sum +
        (List.map (sign m) (labels m.length)).sum =
        if false :: m = false :: zeroWord m.length then (2 : Int)^(m.length+1) else 0
      rw [ih, Int.pow_succ]
      split <;> split <;> grind
    | true =>
      simp [Function.comp_def, sign, sum_neg, zeroWord, List.replicate_succ]
      change (List.map (sign m) (labels m.length)).sum + _ = 0
      omega

private theorem zero_first (d : Nat) : ∃ xs, labels d = zeroWord d :: xs := by
  induction d with
  | zero => exact ⟨[], rfl⟩
  | succ d ih =>
    obtain ⟨xs, h⟩ := ih
    rw [labels, h]
    exact ⟨_, rfl⟩

/-- Puncturing removes the contribution +1 from the all-zero word. -/
theorem punctured_sum (m : Word) :
    (((labels m.length).erase (zeroWord m.length)).map (sign m)).sum =
      if m = zeroWord m.length then (2 : Int)^m.length - 1 else -1 := by
  obtain ⟨xs, h⟩ := zero_first m.length
  have full := complete_sum m
  rw [h, List.map_cons, List.sum_cons, sign_zero] at full
  rw [h, List.erase_cons_head]
  by_cases hm : m = zeroWord m.length
  · rw [ite_eq_left hm] at full ⊢
    omega
  · rw [ite_eq_right hm] at full ⊢
    omega

end Sieve.Walsh
