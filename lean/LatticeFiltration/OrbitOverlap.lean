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

/-- Inclusion-exclusion over a common list of sites. Repeated sites
contribute with their multiplicity on both sides. -/
theorem three_counts {α : Type} (xs : List α) (a b c : α → Bool) :
    xs.countP (fun x => a x || b x || c x) +
    xs.countP (fun x => a x && b x) + xs.countP (fun x => a x && c x) +
    xs.countP (fun x => b x && c x) =
    xs.countP a + xs.countP b + xs.countP c +
    xs.countP (fun x => a x && b x && c x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases a x <;> cases b x <;> cases c x <;> simp <;> omega

private def triple (xs : List Nat) : List Nat × Nat :=
  let shift (t : Nat) := xs.map fun x => (x + 30*t) % 330
  let ys := shift 3
  let zs := shift 6
  (xs.filter (fun x => ys.contains x && zs.contains x), (xs ++ ys ++ zs).eraseDups.length)

/-- The translates at periods 0, 3 and 6 have different intersections
and cover different numbers of sites despite matching pair counts. -/
theorem triple_distinguishes :
    triple leftSites = ([185,235,255,275], 25) ∧
    triple rightSites = ([165,185,235,255,275], 26) := by
  decide

end LatticeFiltration.OrbitOverlap

namespace LatticeFiltration.Observations

variable {α β γ δ : Type}

/-- Every pair with the same observation agrees on the target. -/
def Determines (read : α → β) (target : α → γ) : Prop :=
  ∀ x y, read x = read y → target x = target y

/-- There is no need to specify a decoder on records that never occur.
Choosing one representative per attained value is noncomputable. -/
theorem determines_iff_decoder (read : α → β) (target : α → γ) :
    Determines read target ↔
      ∃ decode : {b : β // ∃ x, read x = b} → γ,
        ∀ x, decode ⟨read x, x, rfl⟩ = target x := by
  constructor
  · intro h
    refine ⟨fun b => target (Classical.choose b.property), fun x => ?_⟩
    exact h _ x (Classical.choose_spec (show ∃ y, read y = read x from ⟨x, rfl⟩))
  · rintro ⟨decode, ok⟩ x y eq
    rw [← ok x, ← ok y]
    exact congrArg decode (Subtype.ext eq)

theorem Determines.pair {read : α → β} {target : α → γ}
    (h : Determines read target) (extra : α → δ) :
    Determines (fun x => (read x, extra x)) target :=
  fun x y eq => h x y (congrArg Prod.fst eq)

/-- The two readings share the middle bit. Their XOR cancels it. -/
theorem xor_pair :
    let ab := fun (x : Bool × Bool × Bool) => Bool.xor x.1 x.2.1
    let bc := fun (x : Bool × Bool × Bool) => Bool.xor x.2.1 x.2.2
    let ac := fun (x : Bool × Bool × Bool) => Bool.xor x.1 x.2.2
    Determines (fun x => (ab x, bc x)) ac ∧ ¬ Determines ab ac ∧ ¬ Determines bc ac := by
  intro ab bc ac
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · apply (determines_iff_decoder _ _).mpr
    refine ⟨fun r => Bool.xor r.val.1 r.val.2, ?_⟩
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · exact Bool.false_ne_true (h (false,false,false) (false,false,true) rfl)
  · exact Bool.false_ne_true (h (false,false,false) (true,false,false) rfl)

/-- In the ambient domain the restricted preimage is the intersection
of the restricting predicate with the original preimage. -/
theorem restricted_preimage (f : α → β) (R : α → Prop) (W : β → Prop) (x : α) :
    (∃ z : {y // R y}, z.val = x ∧ W (f z.val)) ↔ R x ∧ W (f x) := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    exact ⟨z.property, hz⟩
  · rintro ⟨hx, hw⟩
    exact ⟨⟨x, hx⟩, rfl, hw⟩

/-- For ambient dimension n, restricted dimension r, preimage dimension
u and intersection dimension m, clear the denominators of the share bound. -/
theorem restriction_share (n r u m : Nat) (hr : r ≤ n) (hm : m ≤ r) (hu : m ≤ u) :
    m*n ≤ u*r + (n-r)*r := by
  calc
    m*n = m*r + (n-r)*m := by
      rw [Nat.mul_comm (n-r) m, ← Nat.mul_add, Nat.add_sub_of_le hr]
    _ ≤ u*r + (n-r)*r := Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ hm)

end LatticeFiltration.Observations
