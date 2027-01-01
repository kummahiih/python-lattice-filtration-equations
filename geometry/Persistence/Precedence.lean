import Persistence.AmbientTests

/-!
CCXXIX §5.3. Give the precedence relation on integer-indexed deletion
events exactly the endpoints of the geometrically indexed grades.
Relate the suffix recursion on ascending words to every deletion prefix.
-/
noncomputable section
namespace Persistence.Profile

open LatticeFiltration PrimeFlags FiniteIncidence

theorem rankList_length {d : ℕ} (r : Fin d → ℕ) : (rankList r).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [rankList,List.length_cons,ih]

/-- Every deletion prefix, including the empty and complete ones. -/
theorem passes_prefixes (ok : State → Bool) (w : List ℕ) :
    PrimeFlags.passes ok w ↔ ∀ t ≤ w.length, ok (counts (w.reverse.take t)) = true := by
  induction w with
  | nil => simp [PrimeFlags.passes]
  | cons i w ih =>
    have short (t) (ht : t ≤ w.length) :
        (i :: w).reverse.take t = w.reverse.take t := by
      rw [List.reverse_cons,List.take_append_of_le_length (by simpa using ht)]
    have full : counts ((i :: w).reverse.take (i :: w).length) = counts (i :: w) := by
      rw [List.take_of_length_le (by simp)]
      funext a
      exact List.count_reverse
    rw [PrimeFlags.passes,ih]
    constructor
    · rintro ⟨all,rest⟩ t ht
      rcases ht.eq_or_lt with rfl|lt
      · rwa [full]
      have h : t ≤ w.length := Nat.le_of_lt_succ lt
      rw [short t h]
      exact rest t h
    · intro test
      refine ⟨by simpa only [full] using test (i :: w).length le_rfl,?_⟩
      intro t ht
      rw [← short t ht]
      exact test t (ht.trans (Nat.le_succ _))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Submodule ℤ E} {d : ℕ}
    (z : Profile M d) (α β : Fin d → ℕ → ℝ) (T : ℝ)
    (ma : ∀ i a b, a ≤ b → b ≤ z.width i → α i a ≤ α i b)
    (mb : ∀ i a b, a ≤ b → b ≤ z.width i → β i a ≤ β i b)
    (old : ∀ i j : Fin d, j.val = i.val + 1 → α i 0 < β j 0)
    (fa : ∀ i, α i (z.width i) = α i 0 + T)
    (fb : ∀ i, β i (z.width i) = β i 0 + T)

private def row (f : Fin d → ℕ → ℝ) (i a : ℕ) :=
  if h : i < d then f ⟨i,h⟩ a else 0

private theorem row_eq (f : Fin d → ℕ → ℝ) (i : Fin d) (a : ℕ) : row f i.val a = f i a := by
  rw [row,dite_eq_left i.isLt]

/-- Values at out-of-range indices are unused. The grade count and
each row length come from the given geometric profile. -/
def geometricTable : Endpoints (rankList z.width) ℝ where
  last := row α
  first := row β
  shift := T
  lastMono := by
    intro i hi a b ab hb
    rw [rankList_length] at hi
    rw [rank_entry z.width (⟨i,hi⟩ : Fin d)] at hb
    rw [row,row,dite_eq_left hi,dite_eq_left hi]
    exact ma _ _ _ ab hb
  firstMono := by
    intro i hi a b ab hb
    rw [rankList_length] at hi
    rw [rank_entry z.width (⟨i,hi⟩ : Fin d)] at hb
    rw [row,row,dite_eq_left hi,dite_eq_left hi]
    exact mb _ _ _ ab hb
  old := by
    intro i hi
    rw [rankList_length] at hi
    have lt : i < d := by omega
    rw [row,row,dite_eq_left lt,dite_eq_left hi]
    exact old _ _ rfl
  finalLast := by
    intro i hi
    rw [rankList_length] at hi
    rw [rank_entry z.width (⟨i,hi⟩ : Fin d),row,row,dite_eq_left hi,dite_eq_left hi]
    exact fa _
  finalFirst := by
    intro i hi
    rw [rankList_length] at hi
    rw [rank_entry z.width (⟨i,hi⟩ : Fin d),row,row,dite_eq_left hi,dite_eq_left hi]
    exact fb _

@[simp] theorem geometricTable_last (i : Fin d) (a : ℕ) :
    (z.geometricTable α β T ma mb old fa fb).last i.val a = α i a :=
  row_eq α i a

@[simp] theorem geometricTable_first (i : Fin d) (a : ℕ) :
    (z.geometricTable α β T ma mb old fa fb).first i.val a = β i a :=
  row_eq β i a

/-- This equivalence holds for every word. Only valid schedules
will subsequently be counted as complete histories. -/
theorem test_criterion (w : List ℕ) :
    PrimeFlags.passes (endpointTest (z.geometricTable α β T ma mb old fa fb)) w ↔
      ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
        α i ((w.reverse.take t).count i.val) < β j ((w.reverse.take t).count j.val) := by
  rw [passes_prefixes]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [test_iff,Feasible,rankList_length]
  constructor
  · intro test i j adj
    have h := test i.val (by omega)
    rw [← adj,geometricTable_last,geometricTable_first] at h
    exact h
  · intro test i hi
    let x : Fin d := ⟨i,by omega⟩
    let y : Fin d := ⟨i+1,hi⟩
    change (z.geometricTable α β T ma mb old fa fb).last x.val _ <
      (z.geometricTable α β T ma mb old fa fb).first y.val _
    rw [geometricTable_last,geometricTable_first]
    exact test x y rfl

end Persistence.Profile
