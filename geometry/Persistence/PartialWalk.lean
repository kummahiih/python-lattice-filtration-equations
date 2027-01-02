import Persistence.StageLaw

/-!
CCXXIX Proposition 9.1. The states are actual submodules. Lists omit
the fixed bottom and record insertions as in Split.Walk. The exponents
for deletion in manuscript order are therefore read in reverse.
-/
noncomputable section
namespace Persistence.Packing
open LatticeFiltration PrimeFlags FiniteIncidence
open Split (multiple)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {I : Type} {p : ℕ}

/-- The list of insertions records an index p^k at every step. Zero
exponents are allowed so that repeated internal states are retained. -/
def partialWalk (M : Submodule ℤ E) (p : ℕ) :
    Submodule ℤ E → List (Submodule ℤ E) → List ℕ → Prop
  | N, [], [] => N = M
  | N, L :: tail, k :: ks => N ≤ L ∧ N.toAddSubgroup.relIndex L.toAddSubgroup = p ^ k ∧
      partialWalk M p L tail ks
  | _, _, _ => False

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem partial_end {N : Submodule ℤ E} {ns ks} (h : partialWalk M p N ns ks) :
    N ≤ M := by
  induction ns generalizing N ks with
  | nil =>
    cases ks with
    | nil => exact le_of_eq h
    | cons => simp [partialWalk] at h
  | cons L ns ih =>
    cases ks with
    | nil => simp [partialWalk] at h
    | cons k ks => exact h.1.trans (ih h.2.2)

private theorem partial_coordinate (c : Chart M I) {N : Submodule ℤ E} (h : Between M N p) :
    ∃ S : Intermediate p I, realize (flat c) S = N := by
  let S : Intermediate p I :=
    { mem := fun x => flat c x ∈ N
      closed := by
        intro x y hx hy k
        change flat c (x - k • y) ∈ N
        rw [map_sub,map_smul]
        exact N.sub_mem hx (N.smul_mem k hy)
      multiples := by
        intro x
        have e : PrimeFlags.mul (p:ℤ) x = p • x := by funext i; simp [PrimeFlags.mul]
        rw [e,map_nsmul]
        exact h.lower _ (c x).property }
  refine ⟨S,le_antisymm ?_ ?_⟩
  · rintro _ ⟨_,m,rfl⟩
    exact m
  intro z hz
  obtain ⟨w,rfl⟩ := onto c z (h.upper hz)
  exact ⟨w,hz,rfl⟩

theorem graded_walk (c : Chart M I) (hp : 0 < p) (S : Intermediate p I)
    (zs : History p I) (ks : List ℕ) :
    GradedPath S zs ks ↔ partialWalk M p (realize (flat c) S) (zs.map (realize (flat c))) ks := by
  induction zs generalizing S ks with
  | nil =>
    cases ks with
    | cons => simp [GradedPath,partialWalk]
    | nil =>
      have top : realize (flat c) (PrimeFlags.top p _) = M := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨w,_,rfl⟩
          exact (c w).property
        intro x hx
        obtain ⟨w,rfl⟩ := onto c x hx
        exact ⟨w,trivial,rfl⟩
      exact ⟨fun h => (congrArg (realize (flat c)) (show S = PrimeFlags.top p _ from h)).trans top,
        fun h => realize_injective c (Eq.trans h top.symm)⟩
  | cons Y ys ih =>
    cases ks with
    | nil => simp [GradedPath,partialWalk]
    | cons k ks =>
      simp only [GradedPath,List.map_cons,partialWalk,index_iff_relIndex (flat_inj c)
        (pow_pos hp k),ih,and_assoc]

variable [Fact p.Prime]

/-- Every partial path between the specified endpoints and only such a
path corresponds to an integral-coordinate graded path. -/
theorem partial_iff (c : Chart M I) (ns : List (Submodule ℤ E)) (ks : List ℕ) :
    partialWalk M p (multiple p M) ns ks ↔
      ∃ zs, GradedPath (bottom p I) zs ks ∧ zs.map (realize (flat c)) = ns := by
  rw [← realize_bottom c]
  have hp := (Fact.out : p.Prime).pos
  generalize bottom p I = S
  constructor
  · intro h
    induction ns generalizing S ks with
    | nil => exact ⟨[],(graded_walk c hp S [] _).mpr h,rfl⟩
    | cons N ns ih =>
      cases ks with
      | nil => simp [partialWalk] at h
      | cons k ks =>
        have lo := (incl_iff_le (flat_inj c)).mp (bottom_le S)
        rw [realize_bottom] at lo
        have b : Between M N p :=
          ⟨hp,fun z hz => h.1 (lo ⟨z,hz,rfl⟩),partial_end h.2.2⟩
        obtain ⟨T,eq⟩ := partial_coordinate c b
        obtain ⟨zs,_,e⟩ := ih ks T (by rw [eq]; exact h.2.2)
        refine ⟨T::zs,(graded_walk c hp S _ _).mpr ?_,?_⟩
        · rwa [List.map_cons,eq,e]
        · rw [List.map_cons,eq,e]
  · rintro ⟨zs,h,rfl⟩
    exact (graded_walk c hp S _ _).mp h

theorem count_partial {ns ds : List ℕ} (c : Chart M (Blocks ns)) (sum : ns.sum = ds.sum) :
    Count (fun xs => partialWalk M p (multiple p M) xs ds) (multinomial p ds) := by
  have h := (transport_iff c _ _).mpr (partial_normalization (prime p) sum)
  exact h.congr (fun xs => (partial_iff c xs ds).symm)

variable {d t : ℕ} {r : Fin d → ℕ} {ds : List ℕ}

/-- The internal tuple fixes all projected histories, including repeats
on the common clock. Conversely, on a graded path these histories alone
determine membership in the fiber. -/
theorem allocated_iff (D : Allocation p (rankList r) ds t)
    {xs ys : History p (Blocks (rankList r))} (x : realizes D xs)
    {ks : List ℕ} (y : GradedPath (bottom p _) ys ks) (len : xs.length = ys.length) :
    realizes D ys ↔ ∀ i, xs.map (fun S => onGrade r S i) = ys.map (fun S => onGrade r S i) := by
  induction d generalizing ds t ks with
  | zero =>
    change Allocation p [] ds t at D
    cases D with
    | nil k =>
      change xs = List.replicate k (bottom p Empty) at x
      have hy : ys = xs := by
        have h := (empty_only (prime p) y).2
        erw [← len,x,List.length_replicate] at h
        exact h.trans x.symm
      rw [hy]
      exact ⟨fun _ _ => rfl,fun _ => x⟩
  | succ d ih =>
    change Allocation p (r 0 :: rankList (fun i : Fin d => r i.succ)) ds t at D
    cases D with
    | @cons n t ns us vs a h l tail =>
      let r' := fun i : Fin d => r i.succ
      obtain ⟨nested,_,ws,_,_,_,path⟩ := partial_projects (prime p)
        (W:=bottom p (Sum (PrimeFlags.Coord (r 0)) (Blocks (rankList r')))) y
      rw [second_bottom] at path
      change Nested (bottom p _) xs ∧ xs.map first = a ∧ realizes tail (xs.map second) at x
      change (Nested (bottom p _) ys ∧ ys.map first = a ∧ realizes tail (ys.map second)) ↔ _
      have tailEq := ih tail x.2.2 path (by erw [List.length_map,List.length_map,len]; rfl)
      have head (zs : History p (Blocks (rankList r))) :
          zs.map (fun S => onGrade r S 0) =
            (zs.map first).map (reorder (toCoord (r 0)).reverse) := by
        erw [List.map_map]; rfl
      have rest (zs : History p (Blocks (rankList r))) (i : Fin d) :
          zs.map (fun S => onGrade r S i.succ) =
            (zs.map second).map (fun S => onGrade r' S i) := by
        erw [List.map_map]; rfl
      constructor
      · intro hit i
        cases i using Fin.cases with
        | zero => rw [head,head,x.2.1,hit.2.1]
        | succ i => rw [rest,rest]; exact tailEq.mp hit.2.2 i
      intro eq
      refine ⟨nested,?_,tailEq.mpr ?_⟩
      · have at0 := eq 0
        rw [head,head,x.2.1] at at0
        apply (List.map_injective_iff (f:=reorder (p:=p) (toCoord (r 0)).reverse)).mpr
          (Function.LeftInverse.injective (undo _))
        exact at0.symm
      · intro i
        simpa only [rest] using eq i.succ

/-- Realizing a projected history yields an actual chain of subgroups
in the projected grade, with the allocations as its index exponents. -/
theorem partial_on_grade {zs : History p (Blocks (rankList r))}
    (h : GradedPath (bottom p _) zs ds) (i : Fin d)
    (c : Chart M (Fin (r i))) :
    ∃ ks, ks.length = ds.length ∧
      partialWalk M p (multiple p M) (zs.map fun S => realize (flat c) (onGrade r S i)) ks := by
  induction d generalizing ds with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    let r' := fun i : Fin d => r i.succ
    obtain ⟨_,us,vs,_,_,left,right⟩ := partial_projects (prime p)
      (W:=bottom p (Sum (PrimeFlags.Coord (r 0)) (Blocks (rankList r')))) h
    rw [first_bottom] at left
    rw [second_bottom] at right
    cases i using Fin.cases with
    | zero =>
      have path := (graded_walk (change c (toCoord (r 0))) (Fact.out : p.Prime).pos
        _ _ _).mp left
      rw [realize_bottom] at path
      erw [List.map_map] at path
      refine ⟨us,?_,?_⟩
      · erw [← graded_length left,List.length_map,graded_length h]
      · refine Eq.mp (congrArg (fun f => partialWalk M p (multiple p M) (zs.map f) us) ?_) path
        funext S
        exact realize_change c (toCoord (r 0)) (first S)
    | succ i =>
      obtain ⟨ks,len,path⟩ := ih right i c
      refine ⟨ks,?_,?_⟩
      · erw [len,← graded_length right,List.length_map,graded_length h]
      erw [List.map_map] at path
      exact path

end Persistence.Packing
