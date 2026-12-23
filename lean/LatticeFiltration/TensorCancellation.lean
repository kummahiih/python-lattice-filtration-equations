import LatticeFiltration.TensorSubgrids

/-!
CCXII. The two predicates describe opposite comparisons on marked cells.
Requests are lists so a repeated arrow counts again when checking balance.
-/
namespace LatticeFiltration.TensorCancellation

variable {I V : Type}

/-- At the reverse arrow, all other forward requests hold but this reverse fails. -/
def errorAt (P N : I → Prop) (i : I) : Prop :=
  (∀ j, j ≠ i → P j) ∧ ¬ N i

theorem no_error_iff (P N : I → Prop) (total : ∀ i, P i ∨ N i) :
    (∀ i, ¬ errorAt P N i) ↔ ((∀ i, P i) → ∀ i, N i) := by
  constructor
  · intro h hp i
    exact Classical.byContradiction fun hn => h i ⟨fun j _ => hp j, hn⟩
  · rintro h i ⟨others, hn⟩
    have forward : ∀ j, P j := by
      intro j
      by_cases eq : j = i
      · subst j
        exact (total i).elim (fun hp => hp) (fun hni => False.elim (hn hni))
      · exact others j eq
    exact hn (h forward i)

/-- Both directions can hold at a tie. Totality rules out two missing directions. -/
theorem errors_iff (P N : I → Prop) (total : ∀ i, P i ∨ N i) :
    ((∀ i, ¬ errorAt P N i) ∧ (∀ i, ¬ errorAt N P i)) ↔
    ((∀ i, P i) ↔ (∀ i, N i)) := by
  have rev : ∀ i, N i ∨ P i := fun i => (total i).elim Or.inr Or.inl
  rw [no_error_iff P N total, no_error_iff N P rev]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

def covers (D : List (V × V)) (K : V → V → Prop) : Prop :=
  ∀ e ∈ D, K e.1 e.2

variable {A L : Type}

/-- Cells can carry arbitrarily many coordinates. Each occurrence of a
factor contributes its label's integer score to the score of the cell. -/
def score (coord : A → V → L) (weight : A → L → Int) : List A → V → Int
  | [], _ => 0
  | i :: rest, v => weight i (coord i v) + score coord weight rest v

def Balanced (D : List (V × V)) (coord : A → V → L) (factors : List A) : Prop :=
  ∀ i ∈ factors, (D.map (fun p => coord i p.1)).Perm (D.map (fun p => coord i p.2))

private theorem perm_sum (f : V → Int) {s t : List V} (h : s.Perm t) :
    (s.map f).sum = (t.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem split_sum (D : List (V × V)) (side : V × V → V)
    (coord : A → V → L) (weight : A → L → Int) (i : A) (rest : List A) :
    (D.map (fun p => score coord weight (i :: rest) (side p))).sum =
    ((D.map (fun p => coord i (side p))).map (weight i)).sum +
    (D.map (fun p => score coord weight rest (side p))).sum := by
  induction D with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, score] at ih ⊢
    omega

/-- Adding one more balanced factor preserves equality of the endpoint totals. -/
theorem equal_totals (D : List (V × V)) (coord : A → V → L)
    (weight : A → L → Int) (factors : List A) (h : Balanced D coord factors) :
    (D.map (fun p => score coord weight factors p.1)).sum =
    (D.map (fun p => score coord weight factors p.2)).sum := by
  induction factors with
  | nil => rfl
  | cons i rest ih =>
    have step := perm_sum (weight i) (h i (by simp))
    have tail : Balanced D coord rest :=
      fun j hj => h j (List.mem_cons.mpr (Or.inr hj))
    refine (split_sum D Prod.fst coord weight i rest).trans ?_
    rw [step, ih tail]
    exact (split_sum D Prod.snd coord weight i rest).symm

private theorem all_equal (D : List (V × V)) (s t : V × V → Int)
    (total : (D.map s).sum = (D.map t).sum)
    (weak : ∀ p ∈ D, s p ≤ t p) : ∀ p ∈ D, s p = t p := by
  let pairs := D.map (fun p => (s p, t p))
  have eq : (pairs.map Prod.fst).sum = (pairs.map Prod.snd).sum := by
    simpa [pairs, Function.comp_def] using total
  have le : ∀ p ∈ pairs, p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact weak e he
  intro p hp
  exact (TensorSubgrids.balanced_ties pairs le).2 eq (s p, t p)
    (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- One cancellation rule for any number of factors, repetitions and ties. -/
theorem cancellation (D : List (V × V)) (coord : A → V → L)
    (weight : A → L → Int) (factors : List A) (bal : Balanced D coord factors)
    (K : V → V → Prop)
    (rep : ∀ x y, K x y ↔ score coord weight factors x ≤ score coord weight factors y) :
    covers D K ↔ covers D (fun x y => K y x) := by
  have total := equal_totals D coord weight factors bal
  constructor
  · intro fw e he
    have eq := all_equal D _ _ total (fun p hp => (rep _ _).mp (fw p hp)) e he
    apply (rep _ _).mpr
    omega
  · intro bw e he
    have eq := all_equal D _ _ total.symm (fun p hp => (rep _ _).mp (bw p hp)) e he
    apply (rep _ _).mpr
    omega

/-- In the worked grid the only linear restriction on the six gaps is their sum.
The first three row shifts and the first column shift are fixed to zero. -/
theorem six_gaps (a b c d e f : Int) :
    (∃ r x y z w : Int,
      -x = a ∧ x-y = b ∧ w-z = c ∧ r+y-w = d ∧ z-y = e ∧ y-r = f) ↔
      a+b+c+d+e+f = 0 := by
  constructor
  · rintro ⟨r, x, y, z, w, h₁, h₂, h₃, h₄, h₅, h₆⟩
    omega
  · intro h
    exact ⟨c+d+e, -a, -a-b, -a-b+e, -a-b+e+c, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

/-- If changing any one position can turn rejection into acceptance,
every list of positions determining the predicate must contain them all. -/
theorem must_read (D : List I) (Q : (I → V) → Prop)
    (depends : ∀ x y, (∀ i ∈ D, x i = y i) → (Q x ↔ Q y))
    (x : I → V) (reject : ¬ Q x)
    (accept : ∀ i, ∃ y, Q y ∧ ∀ j, j ≠ i → x j = y j) : ∀ i, i ∈ D := by
  intro i
  obtain ⟨y, hy, same⟩ := accept i
  refine Classical.byContradiction fun absent => ?_
  have agree : ∀ j ∈ D, x j = y j := by
    intro j hj
    exact same j (fun eq => absent (eq ▸ hj))
  exact reject ((depends x y agree).mpr hy)

/-- At one output edge, an ordinary expression on closed views reduces to
Boolean operations on those edge bits. Its ports are independent of them. -/
inductive Test (J : Type) where
  | fixed : Prop → Test J
  | bit : J → Test J
  | join : Test J → Test J → Test J
  | diff : Test J → Test J → Test J

def Test.eval (x : I → Prop) : Test I → Prop
  | .fixed p => p
  | .bit i => x i
  | .join a b => a.eval x ∨ b.eval x
  | .diff a b => a.eval x ∧ ¬ b.eval x

/-- All occurrences of a view read the same edge at this output coordinate. -/
theorem Test.locality (q : Test I) (x y : I → Prop) (h : ∀ i, x i ↔ y i) :
    q.eval x ↔ q.eval y := by
  induction q with
  | fixed => exact Iff.rfl
  | bit i => exact h i
  | join a b ha hb => exact or_congr ha hb
  | diff a b ha hb => exact and_congr ha (not_congr hb)

/-- Each view at this output can inspect at most one variable position.
A failing coordinate that passes on each single repair must cover them all. -/
theorem views_cover {J : Type} (views : List J) (pos : J → I) (read : J → V → Prop)
    (lhs rhs : Test J) (allViews : ∀ j, j ∈ views)
    (x : I → V)
    (reject : ¬ (lhs.eval (fun j => read j (x (pos j))) ↔
                 rhs.eval (fun j => read j (x (pos j)))))
    (repair : ∀ i, ∃ y : I → V,
      (lhs.eval (fun j => read j (y (pos j))) ↔ rhs.eval (fun j => read j (y (pos j)))) ∧
      ∀ k, k ≠ i → x k = y k) : ∀ i, i ∈ views.map pos := by
  let bits := fun (z : I → V) (j : J) => read j (z (pos j))
  refine must_read (views.map pos) (fun z => lhs.eval (bits z) ↔ rhs.eval (bits z))
    ?_ x reject repair
  intro u v same
  have h : ∀ j, bits u j ↔ bits v j := by
    intro j
    unfold bits
    rw [same (pos j) (List.mem_map.mpr ⟨j, allViews j, rfl⟩)]
  exact iff_congr (lhs.locality _ _ h) (rhs.locality _ _ h)

end LatticeFiltration.TensorCancellation
