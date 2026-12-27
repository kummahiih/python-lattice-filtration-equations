import Std

/-! Each entry counts the translates containing one site in the union.
The list is supplied. Its length is the rank in the coordinate model. -/

namespace LatticeFiltration.OrbitOverlap

def first (cs : List Nat) := cs.sum
def second (cs : List Nat) := (cs.map fun c => c*c).sum
def excess (cs : List Nat) := (cs.map fun c => (c-1)*(c-2)).sum

/-- Outside the two consecutive integers k and k+1, the slack
is d(d+1) where d is the distance to the nearer endpoint. -/
private theorem consecutive (k c : Nat) :
    (2*k+1)*c ≤ c*c + k*(k+1) ∧
    ((2*k+1)*c = c*c + k*(k+1) ↔ c = k ∨ c = k+1) := by
  by_cases h : c ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : c*c + (c+d)*(c+d+1) =
        (2*(c+d)+1)*c + d*d + d := by grind
    by_cases hz : d = 0
    · subst d; omega
    · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ c)
    have eq : (k+1+d)*(k+1+d) + k*(k+1) =
        (2*k+1)*(k+1+d) + d*d + d := by grind
    by_cases hz : d = 0
    · subst d; omega
    · omega

theorem integer_bound (cs : List Nat) (k : Nat) :
    (2*k+1)*first cs ≤ second cs + k*(k+1)*cs.length := by
  induction cs with
  | nil => simp [first, second]
  | cons c cs ih =>
    have site := (consecutive k c).1
    simp only [first, second, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_succ]
    omega

theorem integer_bound_eq_iff (cs : List Nat) (k : Nat) :
    (2*k+1)*first cs = second cs + k*(k+1)*cs.length ↔
      ∀ c ∈ cs, c = k ∨ c = k+1 := by
  induction cs with
  | nil => simp [first, second]
  | cons c cs ih =>
    obtain ⟨site, eq⟩ := consecutive k c
    have tail := integer_bound cs k
    rw [List.forall_mem_cons, ← eq, ← ih]
    simp only [first, second, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
    rw [Nat.mul_add, Nat.mul_succ]
    omega

private theorem site_identity (c : Nat) (pos : 0 < c) :
    c*c + 2 = 3*c + (c-1)*(c-2) := by
  match c with
  | 0 => omega
  | 1 => decide
  | n+2 =>
    rw [show n+2-1 = n+1 by omega, show n+2-2 = n by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

/-- Every multiplicity above two contributes a positive correction
to the rank inferred by treating all collisions as double hits. -/
theorem moment_identity (cs : List Nat) (pos : ∀ c ∈ cs, 0 < c) :
    second cs + 2*cs.length = 3*first cs + excess cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have site := site_identity c (pos c (by simp))
    have tail := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    simp only [first, second, excess, List.map_cons, List.sum_cons,
      List.length_cons] at tail ⊢
    omega

/-- With one or two hits per site the two moments determine both
the rank and the exponent of two in the diagonal Gram determinant. -/
theorem binary_recovery (cs : List Nat) (hits : ∀ c ∈ cs, c = 1 ∨ c = 2) :
    second cs + 2*cs.length = 3*first cs ∧
    first cs + 2*cs.count 2 = second cs ∧
    cs.prod = 2 ^ cs.count 2 := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    obtain ⟨rank, doubles, product⟩ :=
      ih (fun x hx => hits x (List.mem_cons_of_mem _ hx))
    simp only [first, second, List.map_cons, List.sum_cons,
      List.length_cons, List.prod_cons] at rank doubles ⊢
    rcases hits c (by simp) with rfl | rfl
    · rw [List.count_cons_of_ne (by decide : (1 : Nat) ≠ 2), Nat.one_mul cs.prod]
      exact ⟨by omega, by omega, product⟩
    · rw [List.count_cons_self, Nat.pow_succ, product]
      exact ⟨by omega, by omega, Nat.mul_comm _ _⟩

theorem five_period_counts :
    let cs := List.replicate 20 1 ++ List.replicate 5 2
    first cs = 30 ∧ second cs = 40 ∧ cs.length = 25 ∧ cs.prod = 32 := by
  decide

private def leftSites : List Nat :=
  [5,21,55,75,95,111,145,165,185,207,235,255,275,291]

private def rightSites : List Nat :=
  [5,21,55,75,95,117,145,165,185,213,235,255,275,315]

private def overlaps (xs : List Nat) : List Nat :=
  (List.range 11).map fun t =>
    (xs.filter fun x => xs.contains ((x + 30*t) % 330)).length

private def covered (xs : List Nat) : Nat :=
  ((List.range 11).flatMap fun t =>
    xs.map fun x => (x + 30*t) % 330).eraseDups.length

/-- Count actual period intersections and distinct covered sites. -/
theorem equal_overlaps_different_ranks :
    leftSites.Nodup ∧ rightSites.Nodup ∧
    overlaps leftSites = [14,0,2,8,0,5,5,0,8,2,0] ∧
    overlaps rightSites = overlaps leftSites ∧
    covered leftSites = 55 ∧ covered rightSites = 66 := by
  decide

end LatticeFiltration.OrbitOverlap
