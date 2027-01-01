import Persistence.Pack
import Persistence.OnGrades

/-! Transport complete prime histories along arbitrary integral coordinates.
There is no choice of splitting in the resulting count of subgroup walks. -/
noncomputable section
namespace Persistence
open LatticeFiltration PrimeFlags

namespace FiniteIncidence

theorem rank_entry {d : ℕ} (r : Fin d → ℕ) (i : Fin d) :
    rankAt (rankList r) i.val = r i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      unfold rankAt
      rw [rankList, Fin.val_succ, List.getElem?_cons_succ]
      exact ih (fun i => r i.succ) i

theorem prefix_bound {d : ℕ} {r : Fin d → ℕ} {w : List ℕ}
    (hw : Schedule (rankList r) w) (i : Fin d) (t : ℕ) :
    (w.reverse.take t).count i.val ≤ r i := by
  have eq : w.count i.val = r i :=
    (congrFun ((schedule_counts _ _).mp hw) i.val).trans (rank_entry _ _)
  simpa only [List.count_reverse,eq] using (List.take_sublist t w.reverse).count_le i.val

end FiniteIncidence

namespace Packing

open FiniteIncidence (ambientState mem_ambientState)
open Split (Walk multiple)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {I : Type} {p : ℕ}

private def pad (I : Type) : Coordinates I (I ⊕ Empty) :=
  ⟨Sum.inl,Sum.elim id Empty.elim,fun _ => rfl,by rintro (i | e); rfl; exact e.elim⟩

/-- Adding an empty last factor makes the existing two-block transport
applicable without changing the lattice or the chart on any vector. -/
private def padded (c : Chart M I) : Split M ⊤ I Empty where
  e := change c (pad I)
  cut := by
    intro x y
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => Submodule.mem_top⟩

private theorem padded_eq (c : Chart M I) (S : Intermediate p (I ⊕ Empty)) :
    realize (padded c).linMap S = realize (flat c) (reorder (pad I).reverse S) :=
  realize_change c (pad I) S

theorem realize_injective (c : Chart M I) :
    Function.Injective (realize (p:=p) (flat c)) := by
  intro X Y eq
  apply PrimeFlags.ext
  intro x
  rw [← mem_realize_apply (flat_inj c),← mem_realize_apply (flat_inj c),eq]

theorem realize_bottom (c : Chart M I) : realize (flat c) (bottom p I) = multiple p M := by
  have h := (padded c).bottom_range (p:=p)
  rwa [padded_eq,reorder_bottom] at h

theorem all_walks (c : Chart M I) (hp : 0 < p) (ns : List (Submodule ℤ E)) :
    Walk M p (multiple p M) ns ↔
      ∃ zs, Valid p I zs ∧ zs.map (realize (flat c)) = ns := by
  rw [(padded c).all_walks hp]
  constructor
  · rintro ⟨zs,h,rfl⟩
    refine ⟨_,(renumber (pad I).reverse ⟨zs,h⟩).property,?_⟩
    simp only [renumber,List.map_map,Function.comp_def,funext (padded_eq c (p:=p))]
  · rintro ⟨zs,h,rfl⟩
    refine ⟨_,(renumber (pad I) ⟨zs,h⟩).property,?_⟩
    simp only [renumber,List.map_map,Function.comp_def,padded_eq,undo]

/-- Direct image under an injection preserves and reflects counts. -/
private theorem count_image_iff {A B : Type} (f : A → B) (inj : Function.Injective f)
    (P : A → Prop) (n : ℕ) :
    Count (fun b => ∃ a, P a ∧ f a = b) n ↔ Count P n := by
  constructor
  · intro h
    have single (b : B) (hb : ∃ a, P a ∧ f a = b) : Count (fun a => f a = b) 1 := by
      obtain ⟨x,_,rfl⟩ := hb
      exact (Count.single x).congr (fun _ => inj.eq_iff.symm)
    have h' := h.fibers (Q:=fun b a => f a = b) single
      (fun _ _ _ _ _ u v => u.symm.trans v)
    rw [Nat.mul_one] at h'
    exact h'.congr (fun a => ⟨by
      rintro ⟨_,⟨x,px,rfl⟩,e⟩
      exact inj e ▸ px,fun pa => ⟨_,⟨a,pa,rfl⟩,rfl⟩⟩)
  · rintro ⟨xs,nd,all,len⟩
    exact ⟨xs.map f,nd.map inj,fun _ => by simp only [List.mem_map,all],by simpa using len⟩

theorem transport_iff (c : Chart M I) (P : History p I → Prop) (n : ℕ) :
    Count (fun ns => ∃ zs, P zs ∧ zs.map (realize (flat c)) = ns) n ↔ Count P n :=
  count_image_iff _ (List.map_injective_iff.mpr (realize_injective c)) _ _

theorem count_walks {ns : List ℕ} (c : Chart M (Blocks ns)) (hp : PrimeFlags.Prime p) :
    Count (Walk M p (multiple p M)) (flags p ns.sum) := by
  have h := (transport_iff c _ _).mpr (all_blocks hp ns).card
  exact h.congr (fun ns => (all_walks c (Nat.zero_lt_of_lt hp.1) ns).symm)

theorem states_iff (c : Chart M I) (Q : Submodule ℤ E → Prop) (zs : History p I) :
    (∀ N ∈ multiple p M :: zs.map (realize (flat c)), Q N) ↔
      ∀ t ≤ zs.length, Q (realize (flat c) (ambientState t zs)) := by
  rw [← realize_bottom c,← List.map_cons]
  constructor
  · intro h t ht
    exact h _ (List.mem_map.mpr ⟨_,List.mem_cons.mpr
      ((mem_ambientState zs _).mp ⟨t,ht,rfl⟩),rfl⟩)
  · intro h N hn
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hn
    obtain ⟨t,ht,rfl⟩ := (mem_ambientState zs S).mpr (List.mem_cons.mp hs)
    exact h t ht

/-- Count a property of all intermediate lattices, including both endpoints,
using exactly the same deletion time in all grades. -/
theorem count_states (c : Chart M I) (hp : 0 < p) (Q : Submodule ℤ E → Prop) (n : ℕ) :
    Count (fun ns => Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, Q N) n ↔
    Count (fun zs => Valid p I zs ∧ ∀ t ≤ zs.length,
      Q (realize (flat c) (ambientState t zs))) n := by
  rw [← transport_iff c]
  have eq (ns) : (Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, Q N) ↔
      ∃ zs, (Valid p I zs ∧ ∀ t ≤ zs.length, Q (realize (flat c) (ambientState t zs))) ∧
        zs.map (realize (flat c)) = ns := by
    rw [all_walks c hp]
    constructor
    · rintro ⟨⟨zs,h,rfl⟩,ok⟩
      exact ⟨zs,⟨h,(states_iff c Q zs).mp ok⟩,rfl⟩
    · rintro ⟨zs,⟨h,ok⟩,rfl⟩
      exact ⟨⟨zs,h,rfl⟩,(states_iff c Q zs).mpr ok⟩
  exact ⟨fun h => h.congr eq,fun h => h.congr (fun ns => (eq ns).symm)⟩

/-- For an event described in terms of the word and internal histories,
the count on the geometric sample space agrees with the ambient count
once its test is identified on the projected histories of each walk. -/
theorem count_ambient {d : ℕ} {r : Fin d → ℕ} (c : Chart M (Blocks (rankList r)))
    (hp : PrimeFlags.Prime p) (Q : Submodule ℤ E → Prop)
    (P : List ℕ → ChainTuple p r → Prop)
    (test : ∀ w L zs, Schedule (rankList r) w → joint w (point hp L) zs →
      ((∀ t ≤ w.length, Q (realize (flat c) (ambientState t zs))) ↔ P w L)) (n : ℕ) :
    Count (fun ns => Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, Q N) n ↔
      Count (AmbientEvent hp P) n := by
  rw [count_states c (Nat.zero_lt_of_lt hp.1)]
  have eq (zs) : (Valid p (Blocks (rankList r)) zs ∧
      ∀ t ≤ zs.length, Q (realize (flat c) (ambientState t zs))) ↔ AmbientEvent hp P zs := by
    rw [point_coverage hp]
    constructor
    · rintro ⟨⟨w,hw,L,h⟩,ok⟩
      rw [FiniteIncidence.joint_length hp hw h] at ok
      exact ⟨w,hw,L,(test w L zs hw h).mp ok,h⟩
    · rintro ⟨w,hw,L,ok,h⟩
      rw [FiniteIncidence.joint_length hp hw h]
      exact ⟨⟨w,hw,L,h⟩,(test w L zs hw h).mpr ok⟩
  exact ⟨fun h => h.congr eq,fun h => h.congr (fun zs => (eq zs).symm)⟩

end Packing
end Persistence
