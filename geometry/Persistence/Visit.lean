import Persistence.HistoryTransport

/-!
CCXXIX Corollary 5.2. Every deletion schedule visits all local times
of each grade. Transfer an all-times test to an intrinsic count of
embedded subgroup walks, retaining both endpoints.
-/
namespace Persistence
open LatticeFiltration PrimeFlags FlagRepresentatives

namespace FiniteIncidence

private theorem visits_count (v : List ℕ) (i k : ℕ) (hk : k ≤ v.count i) :
    ∃ t ≤ v.length, (v.take t).count i = k := by
  induction v generalizing k with
  | nil => simp at hk; exact ⟨0,le_rfl,by simp [hk]⟩
  | cons j v ih =>
    by_cases h : j = i
    · subst j
      cases k with
      | zero => exact ⟨0,Nat.zero_le _,rfl⟩
      | succ k =>
        obtain ⟨t,ht,eq⟩ := ih k (by simpa using hk)
        exact ⟨t+1,Nat.succ_le_succ ht,by simp [eq]⟩
    · obtain ⟨t,ht,eq⟩ := ih k (by simpa [h] using hk)
      exact ⟨t+1,Nat.succ_le_succ ht,by simp [eq,h]⟩

theorem visit {d : ℕ} {r : Fin d → ℕ} {w : List ℕ}
    (hw : Schedule (rankList r) w) (i : Fin d) (k : ℕ) (hk : k ≤ r i) :
    ∃ t ≤ w.length, (w.reverse.take t).count i.val = k := by
  have eq : w.count i.val = r i :=
    (congrFun ((schedule_counts _ _).mp hw) i.val).trans (rank_entry _ _)
  simpa only [List.length_reverse] using
    visits_count w.reverse i.val k (by rw [List.count_reverse,eq]; exact hk)

end FiniteIncidence

namespace Packing
open Split (Walk multiple)
open FiniteIncidence (ambientState_eq_state)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Submodule ℤ E} {p n : ℕ}

/-- An integral coordinate chain traversed downwards visits precisely
the same intermediate lattices as its ascending subgroup walk. -/
theorem grade_states_iff (c : Chart G (Fin n)) (hp : PrimeFlags.Prime p)
    (Q : Submodule ℤ E → Prop) (L : Chain p n) :
    (∀ N ∈ multiple p G :: L.val.map (realize (flat c)), Q N) ↔
      ∀ k ≤ n, Q (realize (flat c) (state k L.val)) := by
  rw [states_iff]
  simp only [(all_fin hp n).size L.val L.property, ambientState_eq_state]

private theorem count_subtype {A : Type} {P Q : A → Prop} {a : ℕ} :
    Count (fun x => P x ∧ Q x) a ↔ Count (fun x : Subtype P => Q x.val) a := by
  constructor
  · intro h
    have single (x : A) (hx : P x ∧ Q x) : Count (fun y : Subtype P => y.val = x) 1 :=
      (Count.single (⟨x,hx.1⟩ : Subtype P)).congr (fun _ => Subtype.ext_iff)
    have h' := h.fibers (Q := fun x (y : Subtype P) => y.val = x) single
      (fun _ _ _ _ _ u v => u.symm.trans v)
    rw [Nat.mul_one] at h'
    exact h'.congr (fun y => ⟨by rintro ⟨_,⟨_,ok⟩,rfl⟩; exact ok,
      fun ok => ⟨y.val,⟨y.property,ok⟩,rfl⟩⟩)
  · rintro ⟨xs,nd,all,len⟩
    refine ⟨xs.map Subtype.val,nd.map Subtype.val_injective,?_,by simpa using len⟩
    intro x
    simp only [List.mem_map,all]
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩

/-- Whole-history predicates are evaluated on the ordered subgroup list. -/
theorem count_history (c : Chart G (Fin n)) (hp : PrimeFlags.Prime p)
    (Q : List (Submodule ℤ E) → Prop) (a : ℕ) :
    Count (fun ns => Walk G p (multiple p G) ns ∧ Q ns) a ↔
      Count (fun L : Chain p n => Q (L.val.map (realize (flat c)))) a := by
  let P (zs : History p (Fin n)) := Valid p (Fin n) zs ∧ Q (zs.map (realize (flat c)))
  have eq (ns) : (Walk G p (multiple p G) ns ∧ Q ns) ↔
      ∃ zs, P zs ∧ zs.map (realize (flat c)) = ns := by
    rw [all_walks c (Nat.zero_lt_of_lt hp.1)]
    constructor
    · rintro ⟨⟨zs,h,rfl⟩,ok⟩
      exact ⟨zs,⟨h,ok⟩,rfl⟩
    · rintro ⟨zs,⟨h,ok⟩,rfl⟩
      exact ⟨⟨zs,h,rfl⟩,ok⟩
  have e : Count P a ↔ Count (fun L : Chain p n => Q (L.val.map (realize (flat c)))) a :=
    count_subtype (P:=Valid p (Fin n)) (Q:=fun zs => Q (zs.map (realize (flat c))))
  rw [← e,← transport_iff c P]
  exact ⟨fun h => h.congr eq,fun h => h.congr (fun ns => (eq ns).symm)⟩

/-- Only valid complete chains are counted. The grade chart may be
chosen independently of the test on the realized lattice. -/
theorem count_grade (c : Chart G (Fin n)) (hp : PrimeFlags.Prime p)
    (Q : Submodule ℤ E → Prop) (a : ℕ) :
    Count (fun ns => Walk G p (multiple p G) ns ∧ ∀ N ∈ multiple p G :: ns, Q N) a ↔
      Count (fun L : Chain p n => ∀ k ≤ n, Q (realize (flat c) (state k L.val))) a := by
  rw [count_states c (Nat.zero_lt_of_lt hp.1),count_subtype]
  have eq (L : Chain p n) := (states_iff c Q L.val).symm.trans (grade_states_iff c hp Q L)
  exact ⟨fun h => h.congr eq,fun h => h.congr (fun L => (eq L).symm)⟩

end Packing
end Persistence
