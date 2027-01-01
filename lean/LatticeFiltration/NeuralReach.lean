import LatticeFiltration.NeuralRefit

/-!
Two paths, one loss, all ranks. The forward and backward arrays test
reachability through admissible flag masks. At a transition one can always
stay on the same path. A change of path needs one inclusion test.
The recurrence below specifies the array entries. For linear work memoize
the entries and use prefix maxima in the two inverse permutations.
-/
namespace LatticeFiltration.NeuralReach

open NeuralHierarchy Std

variable {ι R : Type} [LE R]

/-- Every deletion set comes from one of the two proposed paths. -/
structure Safe (X : List ι) (loss : List ι → R) (F S P : Nat → List ι) : Prop where
  chain : Chain X P
  choice : ∀ i, i ≤ X.length → P i = F i ∨ P i = S i
  bound : ∀ i, i ≤ X.length → loss (P i) ≤ loss (S i)

variable [DecidableEq ι] [DecidableLE R]
variable (loss : List ι → R) (F S : Nat → List ι)

def forward : Nat → Bool
  | 0 => true
  | i + 1 => decide (loss (F (i+1)) ≤ loss (S (i+1))) &&
      (forward i || decide ((S i).Sublist (F (i+1))))

/-- The second index measures distance from the last rank. -/
def backward (n : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => decide (loss (F (n-(k+1))) ≤ loss (S (n-(k+1)))) &&
      (backward n k || decide ((F (n-(k+1))).Sublist (S (n-k))))

def useFlag (n i : Nat) : Bool :=
  forward loss F S i && backward loss F S n (n-i)

def best (n i : Nat) : List ι := if useFlag loss F S n i then F i else S i

theorem left_step (i : Nat) :
    forward loss F S (i+1) = true ↔
      loss (F (i+1)) ≤ loss (S (i+1)) ∧
      (forward loss F S i = true ∨ (S i).Sublist (F (i+1))) := by
  simp [forward]

theorem right_step {i n : Nat} (hi : i < n) :
    backward loss F S n (n-i) = true ↔
      loss (F i) ≤ loss (S i) ∧
      (backward loss F S n (n-(i+1)) = true ∨ (F i).Sublist (S (i+1))) := by
  conv => lhs; lhs; arg 5; rw [show n-i = n-(i+1)+1 by omega]
  rw [backward, show n-(n-(i+1)+1) = i by omega, show n-(n-(i+1)) = i+1 by omega]
  simp

variable {X : List ι} {P : Nat → List ι} {loss F S}

/-- Any safe selector using the flag can enter and leave at that rank. -/
theorem necessary (p : Safe X loss F S P) {i : Nat} (hi : i ≤ X.length)
    (eq : P i = F i) : useFlag loss F S X.length i = true := by
  have fwd : ∀ j, j ≤ X.length → P j = F j → forward loss F S j = true := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro hj same
      apply (left_step ..).mpr
      refine ⟨same ▸ p.bound _ hj, ?_⟩
      rcases p.choice j (by omega) with hf | hs
      · exact Or.inl (ih (by omega) hf)
      · exact Or.inr (by rw [← hs, ← same]; exact p.chain.step _ hj)
  have bwd : ∀ k j, j+k = X.length → P j = F j →
      backward loss F S X.length (X.length-j) = true := by
    intro k
    induction k with
    | zero => intro j hj _; rw [show X.length-j = 0 by omega]; rfl
    | succ k ih =>
      intro j hj same
      apply (right_step _ _ _ (by omega : j < X.length)).mpr
      refine ⟨same ▸ p.bound _ (by omega), ?_⟩
      rcases p.choice (j+1) (by omega) with hf | hs
      · exact Or.inl (ih (j+1) (by omega) hf)
      · exact Or.inr (by rw [← hs, ← same]; exact p.chain.step _ (by omega))
  exact Bool.and_eq_true_iff.mpr ⟨fwd i hi eq, bwd (X.length-i) i (by omega) eq⟩

variable [IsPreorder R]

/-- At every change of path the appropriate cross inclusion holds.
Thus all attainable flag masks can be used *simultaneously*. -/
theorem feasible (loss : List ι → R) (f : Chain X F) (s : Chain X S) :
    Safe X loss F S (best loss F S X.length) := by
  have choice : ∀ i, best loss F S X.length i = F i ∨
      best loss F S X.length i = S i := by
    intro i; unfold best; split <;> simp
  have fromLeft : ∀ i, i ≤ X.length → forward loss F S i = true →
      loss (F i) ≤ loss (S i) := by
    intro i hi h
    cases i with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero (f.size 0 hi),
          List.eq_nil_of_length_eq_zero (s.size 0 hi)]
      exact le_refl _
    | succ i => exact ((left_step ..).mp h).1
  have fromRight : ∀ i, i ≤ X.length → backward loss F S X.length (X.length-i) = true →
      loss (F i) ≤ loss (S i) := by
    intro i hi h
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · rw [eq, f.last, s.last]; exact le_refl _
    · exact ((right_step _ _ _ lt).mp h).1
  refine ⟨⟨?_, ?_, ?_⟩, fun i _ => choice i, ?_⟩
  · intro i hi
    rcases choice i with e | e
    · rw [e, f.size i hi]
    · rw [e, s.size i hi]
  · intro i hi
    have left := left_step loss F S i
    have right := right_step loss F S hi
    unfold best
    split <;> split
    · exact f.step i hi
    · rename_i h hn
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      apply (right.mp b).2.resolve_left
      intro c
      exact hn (Bool.and_eq_true_iff.mpr
        ⟨left.mpr ⟨fromRight (i+1) hi c, Or.inl a⟩, c⟩)
    · rename_i hn h
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      apply (left.mp a).2.resolve_left
      intro c
      exact hn (Bool.and_eq_true_iff.mpr
        ⟨c, right.mpr ⟨fromLeft i (by omega) c, Or.inl b⟩⟩)
    · exact s.step i hi
  · rcases choice X.length with e | e
    · exact e.trans f.last
    · exact e.trans s.last
  · intro i hi
    unfold best; split
    · rename_i h; exact fromLeft i hi (Bool.and_eq_true_iff.mp h).1
    · exact le_refl _

theorem reachable_iff (loss : List ι → R) (f : Chain X F) (s : Chain X S)
    {i : Nat} (hi : i ≤ X.length) :
    useFlag loss F S X.length i = true ↔ ∃ Q, Safe X loss F S Q ∧ Q i = F i := by
  constructor
  · intro h
    exact ⟨_, feasible loss f s, by simp [best, h]⟩
  · rintro ⟨_, p, eq⟩; exact necessary p hi eq

/-- One selector minimizes the loss simultaneously against every safe
two-path selector, at every rank. No strictness or monotonicity needed. -/
theorem optimal (loss : List ι → R) (f : Chain X F) (s : Chain X S) :
    let Q := best loss F S X.length
    Safe X loss F S Q ∧ ∀ P, Safe X loss F S P →
      ∀ i, i ≤ X.length → loss (Q i) ≤ loss (P i) := by
  refine ⟨feasible loss f s, ?_⟩
  intro P p i hi
  rcases p.choice i hi with hf | hs
  · have h := necessary p hi hf
    rw [hf]; simp only [best, h, ite_true]; exact le_refl _
  · rw [hs]; exact (feasible loss f s).bound i hi

theorem dominates_splice (loss : List ι → R) (f : Chain X F) (s : Chain X S)
    {i : Nat} (hi : i ≤ X.length) :
    loss (best loss F S X.length i) ≤ loss (splice X.length loss F S i) := by
  refine (optimal loss f s).2 _ ⟨splice_chain loss f s, ?_, ?_⟩ i hi
  · intro j _; unfold splice; split <;> simp
  · intro j hj; exact splice_le loss F S hj


section Positions
omit [DecidableEq ι]

private theorem ordered {A B : List ι} (nd : X.Nodup) (a : A.Sublist X)
    (b : B.Sublist X) (sub : A ⊆ B) : A.Sublist B := by
  induction X generalizing A B with
  | nil => cases a; cases b; exact .slnil
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    cases a with
    | cons _ ax =>
      cases b with
      | cons _ bx => exact ih tail ax bx sub
      | cons_cons _ bx =>
        apply List.Sublist.cons
        apply ih tail ax bx
        intro i hi
        rcases List.mem_cons.mp (sub hi) with e | h
        · subst i; exact False.elim (absent (ax.subset hi))
        · exact h
    | cons_cons _ ax =>
      cases b with
      | cons _ bx => exact False.elim (absent (bx.subset (sub (by simp))))
      | cons_cons _ bx =>
        apply List.Sublist.cons_cons
        apply ih tail ax bx
        intro i hi
        rcases List.mem_cons.mp (sub (List.mem_cons_of_mem _ hi)) with e | h
        · subst i; exact False.elim (absent (ax.subset hi))
        · exact h

/-- Count a comparison on each running maximum update. -/
def cover (pos : ι → Nat) (high : Nat) : List ι → Nat × Nat
  | [] => (high, 0)
  | x :: xs =>
    let z := cover pos (max high (pos x)) xs
    (z.1, z.2+1)

theorem cover_spec (pos : ι → Nat) (high : Nat) (xs : List ι) (j : Nat) :
    (cover pos high xs).2 = xs.length ∧
    ((cover pos high xs).1 ≤ j ↔ high ≤ j ∧ ∀ x ∈ xs, pos x ≤ j) := by
  induction xs generalizing high with
  | nil => simp [cover]
  | cons x xs ih =>
    obtain ⟨cost, ok⟩ := ih (max high (pos x))
    simp [cover, cost, ok, Nat.max_le, and_assoc]

/-- Supply a source order and the destination's inverse permutation.
The maximum for a prefix tests the cross edge at any requested rank. -/
theorem crossing (nd : X.Nodup) (f : Chain X F) (s : Chain X S)
    (xs : List ι) (pos : ι → Nat) {i j : Nat} (hi : i ≤ X.length) (hj : j ≤ X.length)
    (order : xs.Perm (F i)) (inv : ∀ x ∈ X, x ∈ S j ↔ pos x ≤ j) :
    (cover pos 0 xs).2 = i ∧
    ((cover pos 0 xs).1 ≤ j ↔ (F i).Sublist (S j)) := by
  obtain ⟨cost, ok⟩ := cover_spec pos 0 xs j
  refine ⟨cost.trans (order.length_eq.trans (f.size i hi)), ?_⟩
  rw [ok]
  constructor
  · intro h
    apply ordered nd (f.valid hi) (s.valid hj)
    intro x hx
    exact (inv x ((f.valid hi).subset hx)).mpr (h.2 x (order.mem_iff.mpr hx))
  · intro h
    refine ⟨Nat.zero_le _, ?_⟩
    intro x hx
    have mem := order.mem_iff.mp hx
    exact (inv x ((f.valid hi).subset mem)).mp (h.subset mem)
end Positions

end LatticeFiltration.NeuralReach

namespace LatticeFiltration.NeuralReach.Example
open NeuralHierarchy NeuralRefit

/-- Rational columns for the strict separation between the two guards. -/
def col (i j : Nat) : Rat :=
  match i, j with
  | 0, 0 => 2
  | 1, 4 | 1, 5 | 1, 6 => 1
  | 2, 0 => 5/2
  | 2, 1 => 3/2
  | 2, 2 | 2, 3 => 1/2
  | _, _ => 0

def loss := groupCost (List.range 7) col [()] [0,1,2] id (fun _ _ => 1)
def f := path [0,2,1] [1,0,2]
def s (r : Nat) := [0,2,1].take r

set_option maxHeartbeats 30000000 in
theorem data :
    [0,1,2].map (fun i => [0,1,2].map (fun j => dot (List.range 7) (col i) (col j))) =
      [[4,0,5],[0,3,0],[5,0,9]] ∧
    [0,1,2].map (fun i => loss [i]) = [11/9,3,11/4] ∧
    loss (f 2) = 38/9 ∧ loss (s 2) = 23 := by
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem strict :
    best loss f s 3 1 = s 1 ∧ best loss f s 3 2 = f 2 ∧
    splice 3 loss f s 2 = s 2 ∧
    loss (best loss f s 3 2) < loss (splice 3 loss f s 2) := by
  decide +kernel

end LatticeFiltration.NeuralReach.Example
