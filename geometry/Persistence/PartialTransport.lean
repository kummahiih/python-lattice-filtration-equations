import Persistence.PartialWalk
import Persistence.AmbientTests

/-!
CCXXIX Proposition 9.1 on Euclidean lattices. The tuple consists of
actual projected subgroup lists. A zero local allocation repeats a
state. Only the prescribed times, including both endpoints, are tested.
-/
noncomputable section
namespace Persistence.Profile
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (Allocation History Blocks rankList GradedPath Count realizes)
open Split (multiple)
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {d p t : ℕ} {ds : List ℕ} (z : Profile M d) [Fact p.Prime]

abbrev LocalPaths := ∀ i, List (Submodule ℤ (z.piece i))

def projectedPaths (ns : List (Submodule ℤ E)) : z.LocalPaths :=
  fun i => ns.map (fun N => onBlock N (z.F i.castSucc) (z.F i.succ))

def partialPass (p : ℕ) (C : z.LocalPaths) : Prop :=
  ∀ i j : Fin d, j.val = i.val + 1 →
    List.Forall₂ (fun A B => incoming A ⊤ < outgoing B ⊥)
      (multiple p (z.grade i) :: C i) (multiple p (z.grade j) :: C j)

def partialRetained (p : ℕ) (ds : List ℕ) (ns : List (Submodule ℤ E)) :=
  partialWalk M p (multiple p M) ns ds ∧ ∀ N ∈ multiple p M :: ns, ∀ k, Vertex N (z.F k)

omit [Fact p.Prime] in
private theorem bottom_grade (r : Fin d → ℕ) (i : Fin d) :
    onGrade r (PrimeFlags.bottom p _) i = PrimeFlags.bottom p _ := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [onGrade_zero]
      erw [PrimeFlags.first_bottom,PrimeFlags.reorder_bottom]
    | succ i =>
      rw [onGrade_succ]
      erw [PrimeFlags.second_bottom,ih]

omit [Fact p.Prime] in
theorem multiple_onBlock (p : ℕ) (i : Fin d) :
    onBlock (multiple p M) (z.F i.castSucc) (z.F i.succ) = multiple p (z.grade i) := by
  obtain ⟨c,rep⟩ := z.represents z.basis p
  rw [← realize_bottom c,rep,bottom_grade]
  exact realize_bottom (shapeChart (z.basis i))

/-- The synchronized endpoint comparisons on the projected paths are
equivalent to retention of all marked spans at every visited state. -/
theorem partial_pass_iff {ns} (h : partialWalk M p (multiple p M) ns ds) :
    z.partialPass p (z.projectedPaths ns) ↔ ∀ N ∈ multiple p M :: ns, ∀ k, Vertex N (z.F k) := by
  obtain ⟨c,rep⟩ := z.represents z.basis p
  have one (N : Submodule ℤ E) (hn : N ∈ multiple p M :: ns) :
      (∀ k, Vertex N (z.F k)) ↔ ∀ i j : Fin d, j.val = i.val+1 →
        incoming (onBlock N (z.F i.castSucc) (z.F i.succ)) ⊤ <
          outgoing (onBlock N (z.F j.castSucc) (z.F j.succ)) ⊥ := by
    obtain ⟨zs,_,rfl⟩ := (partial_iff c ns ds).mp h
    rw [← realize_bottom c,← List.map_cons] at hn
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp hn
    have b := bounded c S
    have := discrete_sub b.upper
    have := b.lattice
    have full (k) := b.full.mp (z.full k)
    rw [indexed_boundary_tests z.F z.mono z.first z.last full]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
    rw [last_onBlock (full _) (full _) (z.step i),first_onBlock (full _) (full _) (z.step j)]
  have step (i j : Fin d) :
      List.Forall₂ (fun A B => incoming A ⊤ < outgoing B ⊥)
        (multiple p (z.grade i) :: z.projectedPaths ns i)
        (multiple p (z.grade j) :: z.projectedPaths ns j) ↔
      ∀ N ∈ multiple p M :: ns, incoming (onBlock N (z.F i.castSucc) (z.F i.succ)) ⊤ <
        outgoing (onBlock N (z.F j.castSucc) (z.F j.succ)) ⊥ := by
    unfold projectedPaths
    rw [← z.multiple_onBlock p i,← z.multiple_onBlock p j]
    change List.Forall₂ (fun A B => incoming A ⊤ < outgoing B ⊥)
      ((multiple p M :: ns).map (fun N => onBlock N (z.F i.castSucc) (z.F i.succ)))
      ((multiple p M :: ns).map (fun N => onBlock N (z.F j.castSucc) (z.F j.succ))) ↔ _
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact ⟨fun ok N hn => (one N hn).mpr fun i j adj => (step i j).mp (ok i j adj) N hn,
    fun ok i j adj => (step i j).mpr fun N hn => (one N hn).mp (ok N hn) i j adj⟩

omit [Fact p.Prime] in
private theorem projected_map (c : Chart M z.Domain) (rep : z.Represents z.basis p c)
    (xs : History p z.Domain) (i : Fin d) :
    z.projectedPaths (xs.map (realize (flat c))) i =
      (xs.map (fun S => onGrade z.width S i)).map (realize (flat (shapeChart (z.basis i)))) := by
  rw [projectedPaths,List.map_map,List.map_map]
  exact List.map_congr_left (fun S _ => rep S i)

theorem partial_grades {ns} (h : partialWalk M p (multiple p M) ns ds) (i : Fin d) :
    ∃ ks, ks.length = ds.length ∧
      partialWalk (z.grade i) p (multiple p (z.grade i)) (z.projectedPaths ns i) ks := by
  obtain ⟨c,rep⟩ := z.represents z.basis p
  obtain ⟨zs,path,rfl⟩ := (partial_iff c ns ds).mp h
  rw [z.projected_map c rep,List.map_map]
  exact partial_on_grade path i (shapeChart (z.basis i))

/-- A specified allocation is exactly a fiber of the geometric map
taking a path to the tuple of its projected subgroup lists. -/
theorem partial_fiber (c : Chart M z.Domain) (rep : z.Represents z.basis p c)
    (D : Allocation p (rankList z.width) ds t)
    {xs : History p z.Domain} (h : realizes D xs) (ns : List (Submodule ℤ E)) :
    (∃ ys, realizes D ys ∧ ys.map (realize (flat c)) = ns) ↔
      partialWalk M p (multiple p M) ns ds ∧
        z.projectedPaths ns = z.projectedPaths (xs.map (realize (flat c))) := by
  have eq (ys : History p z.Domain) (k : GradedPath (PrimeFlags.bottom p _) ys ds) :
      realizes D ys ↔ z.projectedPaths (ys.map (realize (flat c))) =
        z.projectedPaths (xs.map (realize (flat c))) := by
    rw [allocated_iff D h k ((PrimeFlags.graded_length (PrimeFlags.allocated_path D h)).trans
      (PrimeFlags.graded_length k).symm),funext_iff]
    refine forall_congr' fun i => ?_
    rw [z.projected_map c rep,z.projected_map c rep,
      (List.map_injective_iff.mpr (realize_injective (p:=p) (shapeChart (z.basis i)))).eq_iff,
      eq_comm]
  constructor
  · rintro ⟨ys,real,rfl⟩
    have path := PrimeFlags.allocated_path D real
    exact ⟨(partial_iff c _ ds).mpr ⟨ys,path,rfl⟩,(eq ys path).mp real⟩
  rintro ⟨walk,same⟩
  obtain ⟨ys,path,rfl⟩ := (partial_iff c ns ds).mp walk
  exact ⟨ys,(eq ys path).mpr same,rfl⟩

/-- All lifts of the tuple pass or all fail. Both counts are on actual
walks and do not retain the choice of the skew coordinates. -/
theorem partial_multiplicity (c : Chart M z.Domain) (rep : z.Represents z.basis p c)
    (D : Allocation p (rankList z.width) ds t)
    {xs : History p z.Domain} (h : realizes D xs) :
    let C := z.projectedPaths (xs.map (realize (flat c)))
    Count (fun ns => partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) (p ^ t) ∧
    Count (fun ns => z.partialRetained p ds ns ∧ z.projectedPaths ns = C)
      (if z.partialPass p C then p ^ t else 0) := by
  intro C
  have card := ((transport_iff c _ _).mpr (PrimeFlags.allocation_multiplicity (prime p) D)).congr
    (z.partial_fiber c rep D h)
  refine ⟨card,?_⟩
  split
  · rename_i ok
    apply card.congr
    intro ns
    exact ⟨fun ⟨path,e⟩ =>
      ⟨⟨path,(z.partial_pass_iff path).mp (e.symm ▸ ok)⟩,e⟩,fun ⟨path,e⟩ => ⟨path.1,e⟩⟩
  rename_i fail
  apply (Count.empty _).congr
  intro ns
  refine ⟨False.elim,?_⟩
  rintro ⟨⟨path,pass⟩,e⟩
  exact fail (e ▸ (z.partial_pass_iff path).mpr pass)

omit [DiscreteTopology M] [IsZLattice ℝ M] in
/-- Exhaustiveness for all partial histories. The same choice of
integral coordinates works for every list of exponents. -/
theorem partial_coverage (c : Chart M z.Domain) (ns : List (Submodule ℤ E)) :
    partialWalk M p (multiple p M) ns ds ↔
      ∃ t, ∃ D : Allocation p (rankList z.width) ds t,
        ∃ zs, realizes D zs ∧ zs.map (realize (flat c)) = ns := by
  rw [partial_iff c]
  constructor
  · rintro ⟨zs,path,e⟩
    obtain ⟨t,D,hit⟩ := PrimeFlags.allocation_exists (prime p) path
    exact ⟨t,D,zs,hit,e⟩
  rintro ⟨_,D,zs,hit,e⟩
  exact ⟨zs,PrimeFlags.allocated_path D hit,e⟩

theorem partial_total (p : ℕ) [Fact p.Prime] (sum : finrank ℝ E = ds.sum) (z : Profile M d) :
    Count (fun ns => partialWalk M p (multiple p M) ns ds) (PrimeFlags.multinomial p ds) := by
  obtain ⟨c,_⟩ := z.represents z.basis p
  exact count_partial c (z.dimension.trans sum)

/-- Every legal allocation tuple has a geometric lift, with multiplicity
equal to the power from the recursive off-diagonal sum. -/
theorem partial_tuple (c : Chart M z.Domain) (rep : z.Represents z.basis p c)
    (D : Allocation p (rankList z.width) ds t) :
    ∃ C : z.LocalPaths,
      (∀ i, ∃ ks, ks.length = ds.length ∧
        partialWalk (z.grade i) p (multiple p (z.grade i)) (C i) ks) ∧
      (∀ ns, (∃ zs, realizes D zs ∧ zs.map (realize (flat c)) = ns) ↔
        partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) ∧
      Count (fun ns => partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) (p ^ t) ∧
      Count (fun ns => z.partialRetained p ds ns ∧ z.projectedPaths ns = C)
        (if z.partialPass p C then p ^ t else 0) := by
  obtain ⟨xs,_,all,size⟩ := PrimeFlags.allocation_multiplicity (prime p) D
  have pos := pow_pos (Fact.out : p.Prime).pos t
  cases xs with
  | nil => simp at size; omega
  | cons zs xs =>
    have h := (all _).mp List.mem_cons_self
    have walk := (partial_iff c _ ds).mpr ⟨zs,PrimeFlags.allocated_path D h,rfl⟩
    exact ⟨_,z.partial_grades walk,z.partial_fiber c rep D h,z.partial_multiplicity c rep D h⟩

private theorem sum_fibers {X Y : Type} (P : X → Prop) (f : X → Y) (s : Finset Y)
    (n : Y → ℕ) (bounded : ∀ x, P x → f x ∈ s)
    (cnt : ∀ y ∈ s, Count (fun x => P x ∧ f x = y) (n y)) :
    Count P (∑ y ∈ s, n y) := by
  suffices Count (fun x => P x ∧ f x ∈ s) (∑ y ∈ s, n y) from
    this.congr (fun x => and_iff_left_of_imp (bounded x))
  clear bounded
  induction s using Finset.induction_on with
  | empty => simpa using Count.empty X
  | @insert a s ne ih =>
    rw [Finset.sum_insert ne]
    have h := ih (fun y hy => cnt y (Finset.mem_insert_of_mem hy))
    apply ((cnt a (Finset.mem_insert_self _ _)).disjoint h ?_).congr
    · intro x
      simp only [Finset.mem_insert]
      tauto
    rintro x ⟨_,eq⟩ ⟨_,mem⟩
    exact ne (eq ▸ mem)

/-- A finite sum over the actual tuples, without multiplicity from the
chosen coordinates or a refinement to complete histories. -/
theorem partial_sum (p : ℕ) [Fact p.Prime] (sum : finrank ℝ E = ds.sum) (z : Profile M d) :
    ∃ c, z.Represents z.basis p c ∧
    ∃ (T : Finset z.LocalPaths) (e : z.LocalPaths → ℕ),
      (∀ C, C ∈ T ↔ ∃ ns, partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) ∧
      (∀ C ∈ T, (∃ D : Allocation p (rankList z.width) ds (e C), ∀ ns,
        (∃ zs, realizes D zs ∧ zs.map (realize (flat c)) = ns) ↔
          partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) ∧
        Count (fun ns => partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C)
          (p ^ e C)) ∧
      (∑ C ∈ T, p ^ e C) = PrimeFlags.multinomial p ds ∧
      Count (z.partialRetained p ds) (∑ C ∈ T with z.partialPass p C, p ^ e C) := by
  let walk := fun ns => partialWalk M p (multiple p M) ns ds
  have total := partial_total p sum z
  obtain ⟨xs,_,all,_⟩ := total
  let T := (xs.map z.projectedPaths).toFinset
  have mem (C) : C ∈ T ↔ ∃ ns, walk ns ∧ z.projectedPaths ns = C := by
    simp only [T,List.mem_toFinset,List.mem_map,all,walk]
  obtain ⟨c,rep⟩ := z.represents z.basis p
  have choose (C : z.LocalPaths) : ∃ t, C ∈ T →
      (∃ D : Allocation p (rankList z.width) ds t, ∀ ns,
        (∃ zs, realizes D zs ∧ zs.map (realize (flat c)) = ns) ↔
          walk ns ∧ z.projectedPaths ns = C) ∧
      Count (fun ns => walk ns ∧ z.projectedPaths ns = C) (p ^ t) ∧
      Count (fun ns => z.partialRetained p ds ns ∧ z.projectedPaths ns = C)
        (if z.partialPass p C then p ^ t else 0) := by
    by_cases hc : C ∈ T
    · obtain ⟨ns,h,rfl⟩ := (mem C).mp hc
      obtain ⟨t,D,zs,hD,rfl⟩ := (z.partial_coverage c ns).mp h
      exact ⟨t,fun _ => ⟨⟨D,z.partial_fiber c rep D hD⟩,z.partial_multiplicity c rep D hD⟩⟩
    exact ⟨0,fun h => (hc h).elim⟩
  choose e he using choose
  have bound (ns) (h : walk ns) := (mem _).mpr ⟨ns,h,rfl⟩
  refine ⟨c,rep,T,e,mem,fun C h => ⟨(he C h).1,(he C h).2.1⟩,?_,?_⟩
  · exact (sum_fibers walk z.projectedPaths T (fun C => p ^ e C) bound
      (fun C h => (he C h).2.1)).unique (partial_total p sum z)
  rw [Finset.sum_filter]
  exact sum_fibers (z.partialRetained p ds) z.projectedPaths T _ (fun ns h => bound ns h.1)
    (fun C h => (he C h).2.2)

end Persistence.Profile
