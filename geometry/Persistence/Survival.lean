import Persistence.Chains

/-! A geometric survival count for every fixed pair of induced chains and shuffle. -/
noncomputable section
namespace Persistence
open Module Submodule LatticeFiltration.PrimeFlags
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M N : Submodule ℤ E} {U : Submodule ℝ E} {I J : Type} {p : ℕ}

theorem bottom_quotient : quotient M ⊥ U = sect M U := by
  have eq (z : E) : proj ⊥ z = z := by
    have h : (⊥ : Submodule ℝ E).starProjection z = 0 :=
      by simp
    rw [proj_apply,h,sub_zero]
  ext z
  simp [quotient_mem,eq]

namespace Split
variable (s : Split M U I J)

def Clears (A : Intermediate p I) (B : Intermediate p J) : Prop :=
  ∃ l r : ℝ, l < r ∧ Supports (realize s.left A) U l ∧ Supports (realize s.right B) ⊥ r

variable [DiscreteTopology M] [IsZLattice ℝ M]
theorem passes_iff (hp : 0 < p) (hu : Full M U) (lo : ⊥ < U) (hi : U < ⊤)
    (Z : Mixed p I J) : Vertex (realize s.linMap Z) U ↔ s.Clears (first Z) (second Z) := by
  have d := s.bounded hp Z
  have := discrete_sub d.upper
  have := d.lattice
  have c : Cuts (realize s.linMap Z) ⊥ U [⊤] :=
    .next full_bot lo (.last (d.full.mp hu) hi)
  have h := (boundary_tests c).symm
  simpa [Checks,Boundary,vertex_top,bottom_quotient,s.section_eq,s.projected_eq,block,inf_orthogonal_eq_bot,Clears] using h

/-- Only internal flags and a word. Each state tests both endpoint prices. -/
def Allowed : Intermediate p I → Intermediate p J → List (Intermediate p I) →
    List (Intermediate p J) → List Bool → Prop
  | A, B, [], [], [] => s.Clears A B
  | A, B, X :: xs, ys, true :: w => s.Clears A B ∧ Allowed X B xs ys w
  | A, B, xs, Y :: ys, false :: w => s.Clears A B ∧ Allowed A Y xs ys w
  | _, _, _, _, _ => False

theorem path_test (hp : 0 < p) (hu : Full M U) (lo : ⊥ < U) (hi : U < ⊤)
    {Z : Mixed p I J} {as : List (Intermediate p I)} {bs : List (Intermediate p J)}
    {w : List Bool} {zs : List (Mixed p I J)} (f : Follows Z as bs w zs) :
    (∀ L ∈ (Z :: zs).map (realize s.linMap), Vertex L U) ↔
      s.Allowed (first Z) (second Z) as bs w := by
  induction zs generalizing Z as bs w with
  | nil =>
    cases as <;> cases bs <;> cases w <;> simp only [Follows] at f
    simp [Allowed,s.passes_iff hp hu lo hi]
  | cons Y ys ih =>
    rw [List.map_cons,List.forall_mem_cons,s.passes_iff hp hu lo hi]
    cases w with
    | nil => cases as <;> cases bs <;> simp [Follows] at f
    | cons a w =>
      cases a with
      | true =>
        cases as with
        | nil => cases bs <;> simp [Follows] at f
        | cons A as =>
          rw [Follows] at f
          rw [Allowed,ih f.2,f.1.2.1,f.1.2.2]
      | false =>
        cases bs with
        | nil => cases as <;> simp [Follows] at f
        | cons B bs =>
          rw [Follows] at f
          rw [Allowed,ih f.2,f.1.2.1,f.1.2.2]


/-- The survivor count is either the whole geometric fiber or zero.
Both cases refer to actual Euclidean lattice chains. -/
theorem surviving_fiber (hp : LatticeFiltration.PrimeFlags.Prime p)
    (hu : Full M U) (lo : ⊥ < U) (hi : U < ⊤)
    {as : List (Intermediate p I)} {bs : List (Intermediate p J)} {w : List Bool}
    (ha : Path (first (bottom p (I ⊕ J))) as)
    (hb : Path (second (bottom p (I ⊕ J))) bs)
    (hw : Shuffle as.length bs.length w) :
    let Z := bottom p (I ⊕ J)
    let good := s.Allowed (first Z) (second Z) as bs w
    let survivors := fun ns => Walk M p (multiple p M) ns ∧
      (∃ zs, Follows Z as bs w zs ∧ zs.map (realize s.linMap) = ns) ∧
      ∀ L ∈ multiple p M :: ns, Vertex L U
    (good → Count survivors (p ^ cross w)) ∧ (¬ good → Count survivors 0) := by
  intro Z good survivors
  have pos := Nat.zero_lt_of_lt hp.1
  have eq (ns) : survivors ns ↔
      (∃ zs, Follows Z as bs w zs ∧ zs.map (realize s.linMap) = ns) ∧ good := by
    constructor
    · rintro ⟨_,⟨zs,h,rfl⟩,ok⟩
      refine ⟨⟨zs,h,rfl⟩,(s.path_test pos hu lo hi h).mp ?_⟩
      rwa [List.map_cons,show realize s.linMap Z = _ from s.bottom_range]
    · rintro ⟨⟨zs,h,rfl⟩,ok⟩
      refine ⟨(s.all_walks pos _).mpr ⟨zs,follows_path ha hb h,rfl⟩,⟨zs,h,rfl⟩,?_⟩
      have v := (s.path_test pos hu lo hi h).mpr ok
      rwa [List.map_cons,show realize s.linMap Z = _ from s.bottom_range] at v
  constructor
  · intro yes
    exact (s.transport (shuffle_multiplicity hp ha hb hw)).congr (by
      intro ns; rw [eq,and_iff_left yes])
  · intro no
    exact (Count.empty _).congr (fun ns => by rw [eq]; simp [no])

end Split
end Persistence
