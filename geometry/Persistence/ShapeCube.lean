import Persistence.ShapeRange
import Persistence.MixedTests
import Persistence.FirstLossBound

/-!
CCXXIX §8 and CCXXX §6. The cubic count is intrinsic to the ranks
and gaps, even on a different flag in a different Euclidean space.
This lets the comparison range over all ambient realizations.
-/
noncomputable section
namespace Persistence.Profile
open Module LatticeFiltration FiniteIncidence FirstLoss FlagRepresentatives
open PrimeFlags (Count flags rankList)
variable {d p : ℕ} [Fact p.Prime] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] (z : Profile M d)

omit [Fact p.Prime] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem same_gap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Submodule ℤ V} [DiscreteTopology S] [IsZLattice ℝ S] (y : Profile S d)
    (e : z.mean = y.mean) : z.gap = y.gap := by
  funext i
  unfold gap
  rw [e]

omit [Fact p.Prime] in
theorem cube_bases (c : ∀ i, CubicShape (z.normalized i)) :
    ∃ B : z.Bases, ∀ i, Orthonormal ℝ (fun j => (B i j : z.piece i)) := by
  suffices ∀ i, ∃ b : Basis (Fin (z.width i)) ℤ (z.normalized i),
      Orthonormal ℝ (fun j => (b j : z.piece i)) by
    choose b hb using this
    exact ⟨b,hb⟩
  intro i
  obtain ⟨m,b,ob⟩ := c i
  have e : z.width i = m := by
    unfold width
    rw [← ZLattice.rank ℝ (z.normalized i),finrank_eq_card_basis b,Fintype.card_fin]
  subst m
  exact ⟨b,ob⟩

/-- Count both coordinate hits on one flag per grade, in deletion order. -/
def coordinatesEvent (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) (g : Fin d → ℝ) :=
  mixedEvent p r (vulnerable p g) (vulnerable p g)

theorem count_cube (h : z.Exact) (cut : Cutoff p z.width z.gap)
    (c : ∀ i, CubicShape (z.normalized i)) (a : ℕ) :
    Count (survivors M p) a ↔ Count (coordinatesEvent p z.width z.gap) a := by
  obtain ⟨B,ob⟩ := z.cube_bases c
  rw [z.count_vulnerable h B p a]
  suffices coordinatesEvent p z.width z.gap =
      event z.normalized (chart B p) z.gap (vulnerable p z.gap) by rw [this]
  unfold coordinatesEvent mixedEvent event
  apply congrArg (PrimeFlags.AmbientEvent (prime p) (r:=z.width))
  funext w L
  apply propext
  have cmp := cubic_failure z.positive (z.qualifies h cut) B ob (history (prime p) L)
  constructor
  · intro pass i j a b test ha hb
    by_contra fail
    exact (pass i j a b test ha hb).1 test.1 ((cmp i j a b test.1 test.2.1).mp fail)
  intro pass i j a b test ha hb
  exact ⟨fun s hit => (cmp i j a b s test.2.1).mpr hit (pass i j a b test ha hb),
    fun ns => False.elim (ns test.1)⟩

theorem coordinate_minimum (h : z.Exact) (cut : Cutoff p z.width z.gap) :
    ∃ a b, Count (coordinatesEvent p z.width z.gap) a ∧ Count (survivors M p) b ∧ a ≤ b := by
  obtain ⟨a,b,c,t,le⟩ := cubic_minimum z.positive (z.qualifies h cut)
    (z.semistable h) (chart z.basis p)
  refine ⟨a,b,?_,(z.count_vulnerable h z.basis p b).mpr t,le⟩
  unfold coordinatesEvent
  rw [mixed_cubic z.positive (z.qualifies h cut) (fun _ _ v _ => v)]
  exact c

/-- The probability of avoiding double coordinate hits is attained
by the cubic lattice and bounds every realization from below. -/
theorem shape_minimum (h : z.Exact) (cut : Cutoff p z.width z.gap) :
    ∃ a : ℕ, Count (coordinatesEvent p z.width z.gap) a ∧
      Count (survivors z.competitor p) a ∧
      IsLeast (shapeRange z.width z.mean p) ((a:ℚ) / flags p (rankList z.width).sum) := by
  have hr := z.reference_exact h
  have eq := z.reference_gap h
  have cut' : Cutoff p (z.reference h).width (z.reference h).gap := by rw [eq]; exact cut
  have cubes : ∀ i, CubicShape ((z.reference h).normalized i) := by
    intro i
    rw [z.reference_shape h]
    exact ⟨_,_,Cubic.cube_orthonormal _⟩
  obtain ⟨a,pass,mem⟩ := (z.reference h).shape_member hr p
  have c := ((z.reference h).count_cube hr cut' cubes a).mp pass
  rw [eq] at c
  rw [z.reference_mean h] at mem
  refine ⟨a,c,pass,mem,?_⟩
  rintro _ ⟨V,u,v,f,s,t,S,j,k,y,b,hy,r,m,_,pass',rfl⟩
  have g := y.same_gap z m
  have cy : Cutoff p y.width y.gap := by rw [g,r]; exact cut
  obtain ⟨l,u',cl,cu,le⟩ := y.coordinate_minimum hy cy
  rw [g,r] at cl
  have ab : a ≤ b := (c.unique cl).le.trans (le.trans (cu.unique pass').le)
  exact div_le_div_of_nonneg_right (by exact_mod_cast ab) (by positivity)

end Persistence.Profile
