import Persistence.MarkedLaw

/-!
CCXXIX §8.3. Attainment alone follows from the discrete probability
grid. This argument makes no assertion about a semialgebraic partition.
-/
noncomputable section
namespace Persistence.Profile
open Module LatticeFiltration
open PrimeFlags (Count flags rankList)
open Split (Walk multiple)
variable {d : ℕ}

/-- Survival probabilities over all Euclidean lattices with exactly
these canonical ranks and means, including all ambient realizations.
The denominator counts all walks before imposing vertex retention. -/
def shapeRange (r : Fin d → ℕ) (μ : Fin d → ℝ) (p : ℕ) : Set ℚ :=
  {q | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
      (z : Profile M d) (a : ℕ),
      z.Exact ∧ z.width = r ∧ z.mean = μ ∧
      Count (Walk M p (multiple p M)) (flags p (rankList r).sum) ∧
      Count (survivors M p) a ∧ q = (a:ℚ) / flags p (rankList r).sum}

theorem shape_grid (r : Fin d → ℕ) (μ : Fin d → ℝ) (p : ℕ) :
    shapeRange r μ p ⊆
      (fun a : ℕ => (a:ℚ) / flags p (rankList r).sum) '' {a | a ≤ flags p (rankList r).sum} := by
  rintro q ⟨E,i,j,u,v,w,M,b,c,z,a,_,_,_,all,pass,rfl⟩
  exact ⟨a,pass.subset_le all (fun _ hw => hw.1),rfl⟩

theorem shape_finite (r : Fin d → ℕ) (μ : Fin d → ℝ) (p : ℕ) :
    (shapeRange r μ p).Finite :=
  ((Set.finite_le_nat _).image _).subset (shape_grid r μ p)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] (z : Profile M d)

/-- Every lattice of the prescribed type produces an element of the
range. No existence of a count or of an extremizer is assumed. -/
theorem shape_member (h : z.Exact) (p : ℕ) [Fact p.Prime] :
    ∃ a : ℕ, Count (survivors M p) a ∧
      (a:ℚ) / flags p (rankList z.width).sum ∈ shapeRange z.width z.mean p := by
  obtain ⟨a,pass,_⟩ := z.survival_average z.basis p
  rw [← z.all_vertices h p] at pass
  exact ⟨a,pass,E,_,_,_,_,_,M,inferInstance,inferInstance,z,a,h,rfl,rfl,z.total p,pass,rfl⟩

/-- At fixed canonical ranks and means the minimum and maximum
belong to the finite range, so both arise from actual lattices. -/
theorem shape_extrema (h : z.Exact) (p : ℕ) [Fact p.Prime] :
    0 < flags p (rankList z.width).sum ∧
    (shapeRange z.width z.mean p).Finite ∧
    ∃ lo hi : ℚ, IsLeast (shapeRange z.width z.mean p) lo ∧
      IsGreatest (shapeRange z.width z.mean p) hi := by
  have fin := shape_finite z.width z.mean p
  obtain ⟨_,_,mem⟩ := z.shape_member h p
  obtain ⟨lo,least⟩ := fin.isCompact.exists_isLeast ⟨_,mem⟩
  obtain ⟨hi,greatest⟩ := fin.isCompact.exists_isGreatest ⟨_,mem⟩
  exact ⟨PrimeFlags.flags_positive (FiniteIncidence.prime p) _,fin,lo,hi,least,greatest⟩

end Persistence.Profile
