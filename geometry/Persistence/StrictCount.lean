import Persistence.Minimum

/-! Equality in a matrix comparison on actual ambient histories. If
one tuple count were strictly smaller, we could remove one tuple at
that word and still compare. Its ambient fiber is nonempty, ruling out
equality of the ambient counts. -/
noncomputable section
namespace Persistence.FiniteIncidence
open LatticeFiltration AdaptiveFlags FlagRepresentatives
open PrimeFlags (Count NoMore AmbientEvent Schedule rankList ChainTuple)
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ}

private theorem enum_count {A : Type} (u : Uniform A) (P : A → Prop) :
    Count P (count u.outcomes P) := by
  classical
  exact PrimeFlags.count_predicate u.outcomes u.nd u.all P

private theorem strict_count {A : Type} (u : Uniform A) (P Q : A → Prop)
    (sub : ∀ x, P x → Q x) (x : A) (yes : Q x) (no : ¬P x) :
    count u.outcomes P < count u.outcomes Q := by
  have add := (enum_count u P).disjoint (Count.single x)
    (by rintro _ a rfl; exact no a)
  exact add.subset_le (enum_count u Q) (by
    rintro y (h | rfl)
    · exact sub y h
    · exact yes)

/-- Pointwise domination of the tuple counts can only be an equality
on the ambient experiment if it is an equality at every valid word. -/
theorem equal_at_schedule (P Q : List ℕ → ChainTuple p r → Prop)
    (u : Uniform (ChainTuple p r))
    (sub : ∀ w, count u.outcomes (P w) ≤ count u.outcomes (Q w))
    (rev : NoMore (AmbientEvent (prime p) Q) (AmbientEvent (prime p) P))
    (w : List ℕ) (hw : Schedule (rankList r) w) :
    count u.outcomes (P w) = count u.outcomes (Q w) := by
  classical
  by_contra ne
  have strict := lt_of_le_of_ne (sub w) ne
  obtain ⟨L,hL⟩ : ∃ L, Q w L := by
    by_contra! h
    have e : count u.outcomes (Q w) = 0 := by simp [count,h]
    omega
  let R (v : List ℕ) (K : ChainTuple p r) := Q v K ∧ ¬(v = w ∧ K = L)
  have cmp : NoMore (AmbientEvent (prime p) P) (AmbientEvent (prime p) R) := by
    apply PrimeFlags.recombine
    intro v _
    refine ⟨_,_,enum_count u (P v),enum_count u (R v),?_⟩
    by_cases e : v = w
    · subst v
      have add := (enum_count u (R w)).disjoint (Count.single L)
        (by rintro _ a rfl; exact a.2 ⟨rfl,rfl⟩)
      have same : Count (Q w) (count u.outcomes (R w) + 1) := by
        apply add.congr
        intro K
        constructor
        · rintro (a | rfl)
          · exact a.1
          · exact hL
        · intro a
          by_cases eq : K = L
          · exact .inr eq
          · exact .inl ⟨a,fun e => eq e.2⟩
      have q := same.unique (enum_count u (Q w))
      omega
    · exact (sub v).trans ((enum_count u (Q v)).subset_le (enum_count u (R v))
        (fun _ q => ⟨q,fun x => e x.1⟩))
  obtain ⟨a,b,ca,cb,ab⟩ := rev
  obtain ⟨b',k,cb',ck,bk⟩ := cmp
  have eq := cb.unique cb'
  have paths := (PrimeFlags.joint_law (prime p) (PrimeFlags.point (prime p) L) hw).card
  rw [PrimeFlags.point_count, Nat.one_mul] at paths
  have disjoint : ∀ z, AmbientEvent (prime p) R z →
      PrimeFlags.joint w (PrimeFlags.point (prime p) L) z → False := by
    rintro z ⟨v,hv,K,hk,tag⟩ hit
    have e := PrimeFlags.point_unique (prime p) hv hw tag hit
    exact hk.2 ⟨e.2,e.1⟩
  have inc := (ck.disjoint paths disjoint).subset_le ca (by
    rintro z (⟨v,hv,K,hk,tag⟩|hit)
    · exact ⟨v,hv,K,hk.1,tag⟩
    · exact ⟨w,hw,L,hL,hit⟩)
  have pos : 0 < p ^ PrimeFlags.pairs w := pow_pos (Fact.out : p.Prime).pos _
  omega

/-- If the reverse ambient count inequality also holds, every implication
is reversible on every matrix and every scheduled word. The map need not
descend to a map on flags. -/
theorem compare_history_eq (P Q : List ℕ → Flags (Fin p) r → Prop)
    (c : Change (Matrices (Fin p) r))
    (cover : ∀ w X, P w (forget (c.run X)) → Q w (forget X))
    (rev : NoMore
      (AmbientEvent (prime p) (r:=r) (fun w L => Q w.reverse (history (prime p) L)))
      (AmbientEvent (prime p) (r:=r) (fun w L => P w.reverse (history (prime p) L)))) :
    ∀ w, Schedule (rankList r) w → ∀ X,
      Q w.reverse (forget X) → P w.reverse (forget (c.run X)) := by
  classical
  have one (i : Fin d) : Exhaustible (Chain p (r i)) :=
    (GL.finite (n:=r i) (Exhaustible.fin p)).image chainOf (all_chains (prime p))
  obtain ⟨u⟩ := ((Exhaustible.fin d).pi one (fun _ => chainOf (GL.identity _ _))).uniform
  let v := uniform_history (prime p) u
  have mats : Exhaustible (Matrices (Fin p) r) :=
    (Exhaustible.fin d).pi (fun i => GL.finite (n := r i) (Exhaustible.fin p))
      (fun _ => GL.identity _ _)
  obtain ⟨t⟩ := mats.uniform
  obtain ⟨m,hm,fibers⟩ := equal_fibers t
  let family (T : List ℕ → Flags (Fin p) r → Prop) (w : List ℕ) (L : ChainTuple p r) :=
    T w.reverse (history (prime p) L)
  have link (T : List ℕ → Flags (Fin p) r → Prop) (w : List ℕ) :
      count t.outcomes (fun X => T w.reverse (forget X)) = m * count u.outcomes (family T w) := by
    rw [lift_count t.outcomes v forget m fibers]
    simp only [family,v,uniform_history,count,List.countP_map]
    rfl
  have change (w : List ℕ) : count t.outcomes (fun X => P w.reverse (forget (c.run X))) =
      m * count u.outcomes (family P w) :=
    (invariant c t (fun X => P w.reverse (forget X))).trans (link P w)
  have sub (w : List ℕ) : count u.outcomes (family P w) ≤ count u.outcomes (family Q w) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← change,← link]
    exact count_mono _ (cover w.reverse)
  intro w hw X yes
  by_contra no
  have strict := strict_count t _ _ (cover w.reverse) X yes no
  rw [change,link,equal_at_schedule _ _ u sub rev w hw] at strict
  exact lt_irrefl _ strict

/-- If the original implication holds without a change of matrix at
one scheduled word, equality forces its converse at that same matrix. -/
theorem compare_history_eq_at (P Q : List ℕ → Flags (Fin p) r → Prop)
    (c : Change (Matrices (Fin p) r))
    (cover : ∀ w X, P w (forget (c.run X)) → Q w (forget X))
    (rev : NoMore
      (AmbientEvent (prime p) (r:=r) (fun w L => Q w.reverse (history (prime p) L)))
      (AmbientEvent (prime p) (r:=r) (fun w L => P w.reverse (history (prime p) L))))
    (w : List ℕ) (hw : Schedule (rankList r) w)
    (same : ∀ X, P w.reverse (forget X) → Q w.reverse (forget X)) :
    ∀ X, Q w.reverse (forget X) → P w.reverse (forget X) := by
  have mats : Exhaustible (Matrices (Fin p) r) :=
    (Exhaustible.fin d).pi (fun i => GL.finite (n := r i) (Exhaustible.fin p))
      (fun _ => GL.identity _ _)
  obtain ⟨t⟩ := mats.uniform
  have bound := count_mono t.outcomes (compare_history_eq P Q c cover rev w hw)
  rw [invariant c t (fun X => P w.reverse (forget X))] at bound
  intro X yes
  by_contra no
  exact (strict_count t _ _ same X yes no).not_ge bound

end Persistence.FiniteIncidence
