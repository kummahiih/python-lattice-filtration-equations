import Std.Tactic

/-!
CCXIV. Rank accounting for supplied tensor grades. Each input entry is a
weight and a rank. The caller supplies the rule for combining weights.
Grouping uses equality alone. No order, metric or semistability is assumed.
-/
namespace LatticeFiltration.TensorGrades

variable {A B K : Type}

/-- Each occurrence in the left list contributes a full row, even on a tie. -/
def pairs (combine : A → B → K) : List (A × Nat) → List (B × Nat) → List (K × Nat)
  | [], _ => []
  | x :: xs, ys =>
      ys.map (fun y => (combine x.1 y.1, x.2 * y.2)) ++ pairs combine xs ys

theorem pairs_length (combine : A → B → K) (xs : List (A × Nat)) (ys : List (B × Nat)) :
    (pairs combine xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- A selector of zero or one counts the rank of any specified set of weights. -/
def tally (f : K → Nat) : List (K × Nat) → Nat
  | [] => 0
  | p :: ps => f p.1 * p.2 + tally f ps

def total (ps : List (K × Nat)) : Nat := tally (fun _ => 1) ps

private theorem total_cons (p : K × Nat) (ps : List (K × Nat)) :
    total (p :: ps) = p.2 + total ps := by
  simp [total, tally]

private theorem total_append (ps qs : List (K × Nat)) :
    total (ps ++ qs) = total ps + total qs := by
  induction ps with
  | nil => simp [total, tally]
  | cons p ps ih => rw [List.cons_append, total_cons, total_cons, ih, Nat.add_assoc]

private theorem total_row (combine : A → B → K) (x : A × Nat) (ys : List (B × Nat)) :
    total (ys.map (fun y => (combine x.1 y.1, x.2 * y.2))) = x.2 * total ys := by
  induction ys with
  | nil => simp [total, tally]
  | cons y ys ih => rw [List.map_cons, total_cons, total_cons, ih, Nat.mul_add]

theorem total_pairs (combine : A → B → K) (xs : List (A × Nat)) (ys : List (B × Nat)) :
    total (pairs combine xs ys) = total xs * total ys := by
  induction xs with
  | nil => simp [pairs, total, tally]
  | cons x xs ih => rw [pairs, total_append, total_row, ih, total_cons, Nat.add_mul]

variable [DecidableEq K]

/-- Add to the existing grade or create a new one. -/
def addGrade (k : K) (r : Nat) : List (K × Nat) → List (K × Nat)
  | [] => [(k, r)]
  | p :: ps =>
      if k = p.1 then (p.1, r + p.2) :: ps else p :: addGrade k r ps

def groupGrades : List (K × Nat) → List (K × Nat)
  | [] => []
  | p :: ps => addGrade p.1 p.2 (groupGrades ps)

private theorem tally_addGrade (f : K → Nat) (k : K) (r : Nat) (ps : List (K × Nat)) :
    tally f (addGrade k r ps) = f k * r + tally f ps := by
  induction ps with
  | nil => simp [addGrade, tally]
  | cons p ps ih =>
    by_cases h : k = p.1
    · rw [addGrade, ite_eq_left h, tally, tally, h, Nat.mul_add, Nat.add_assoc]
    · rw [addGrade, ite_eq_right h, tally, tally, ih, Nat.add_left_comm]

/-- Grouping preserves every weighted rank sum, including cumulative ranks. -/
theorem tally_groupGrades (f : K → Nat) (ps : List (K × Nat)) :
    tally f (groupGrades ps) = tally f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [groupGrades, tally_addGrade, ih, tally]

def rankAt (k : K) (ps : List (K × Nat)) : Nat :=
  tally (fun w => if w = k then 1 else 0) ps

theorem rankAt_groupGrades (k : K) (ps : List (K × Nat)) :
    rankAt k (groupGrades ps) = rankAt k ps :=
  tally_groupGrades (fun w => if w = k then 1 else 0) ps

private theorem mem_addGrade (w k : K) (r : Nat) (ps : List (K × Nat)) :
    w ∈ (addGrade k r ps).map Prod.fst ↔ w = k ∨ w ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp [addGrade]
  | cons p ps ih =>
    by_cases h : k = p.1
    · simp only [addGrade, ite_eq_left h, List.map_cons, List.mem_cons]
      rw [h]
      constructor
      · exact Or.inr
      · exact fun hz => hz.elim Or.inl id
    · simp only [addGrade, ite_eq_right h, List.map_cons, List.mem_cons, ih]
      exact or_left_comm

theorem mem_groupGrades (w : K) (ps : List (K × Nat)) :
    w ∈ (groupGrades ps).map Prod.fst ↔ w ∈ ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [groupGrades, mem_addGrade, ih, List.map_cons, List.mem_cons]

private theorem nodup_addGrade (k : K) (r : Nat) (ps : List (K × Nat))
    (hn : (ps.map Prod.fst).Nodup) :
    ((addGrade k r ps).map Prod.fst).Nodup := by
  induction ps with
  | nil => simp [addGrade]
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases h : k = p.1
    · rw [addGrade, ite_eq_left h, List.map_cons, List.nodup_cons]
      exact hn
    · rw [addGrade, ite_eq_right h, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hm
      exact ((mem_addGrade _ _ _ _).mp hm).elim (fun e => h e.symm) hn.1

theorem nodup_groupGrades (ps : List (K × Nat)) :
    ((groupGrades ps).map Prod.fst).Nodup := by
  induction ps with
  | nil => simp [groupGrades]
  | cons p ps ih => exact nodup_addGrade p.1 p.2 _ ih

/-- After merging all ties, the rank is still the product of the factor ranks. -/
theorem tensor_total (combine : A → B → K) (xs : List (A × Nat)) (ys : List (B × Nat)) :
    total (groupGrades (pairs combine xs ys)) = total xs * total ys := by
  rw [← total_pairs combine xs ys]
  exact tally_groupGrades (fun _ => 1) (pairs combine xs ys)

-- At weight four the contributions have ranks 2 × 3 and 1 × 1.
example :
    rankAt 4 (groupGrades (pairs Nat.mul [(1, 2), (4, 1)] [(1, 1), (4, 3)])) = 7 := by
  decide

end LatticeFiltration.TensorGrades
