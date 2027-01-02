import Persistence.Deformation
import Persistence.OrthogonalSum
import Persistence.PairIsometry

/-!
CCXXIX §8.1. Realize normalized root lattices in every grade while keeping
the original Euclidean flag and means. The Gram matrix is that of the
differences from a fixed coordinate in the sum-zero lattice, scaled to
unit covolume.
-/
noncomputable section
namespace Persistence.Profile
open Module Submodule Adaptation OrthogonalSum
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem root_piece (pos : 0 < finrank ℝ E) :
    ∃ (R : Submodule ℤ E) (_ : DiscreteTopology R) (_ : IsZLattice ℝ R),
      Normalized R ∧ ∃ w : Fin (finrank ℝ E) → E,
        span ℤ (Set.range w) = R ∧ ∀ a b,
          ⟪w a,w b⟫ = Deformation.scale (finrank ℝ E) 1 * ((if a = b then 1 else 0)+1) := by
  rcases eq_or_lt_of_le (show 1 ≤ finrank ℝ E from pos) with eq|lt
  · refine ⟨Cubic.cube E,inferInstance,inferInstance,Cubic.cube_normalized _,
      (stdOrthonormalBasis ℝ E).toBasis,rfl,?_⟩
    intro a b
    have e : a = b := Fin.ext (by omega)
    subst b
    rw [OrthonormalBasis.coe_toBasis,orthonormal_iff_ite.mp
      (stdOrthonormalBasis ℝ E).orthonormal,ite_eq_left rfl]
    norm_num [Deformation.scale,← eq]
  let k := finrank ℝ E
  let : Fact (1 < k) := ⟨lt⟩
  let : Fact (0 ≤ (1:ℝ)) := ⟨zero_le_one⟩
  let e : Deformation.Ambient k ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have maps := Pair.maps_image e (Deformation.lattice k 1)
  let := maps.discrete
  refine ⟨Pair.image e (Deformation.lattice k 1),maps.discrete,maps.lattice,
    maps.normalized (Deformation.normalized lt zero_le_one le_rfl),
    fun i => e (Deformation.v 1 i),?_,?_⟩
  · rw [Pair.image,Deformation.lattice,map_span,← Set.range_comp]
    rfl
  intro a b
  rw [e.inner_map_map,Deformation.dot zero_le_one]

variable {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {d : ℕ}

/-- An actual Euclidean lattice with the same ordered ranks and means, and
with the normalized root Gram matrix in each integral grade. -/
theorem root_exists (z : Profile M d) (h : z.Exact) :
    ∃ (S : Submodule ℤ E) (_ : DiscreteTopology S) (_ : IsZLattice ℝ S) (y : Profile S d),
      y.Exact ∧ y.width = z.width ∧ y.mean = z.mean ∧
      ∀ i, ∃ w : Fin (y.width i) → y.piece i, span ℤ (Set.range w) = y.normalized i ∧
        ∀ a b, ⟪w a,w b⟫ = Deformation.scale (y.width i) 1 *
          ((if a = b then 1 else 0)+1) := by
  choose R disc lat shape using fun i => root_piece (z.width_pos i)
  let : ∀ i, DiscreteTopology (R i) := disc
  let : ∀ i, IsZLattice ℝ (R i) := lat
  have norm : ∀ i, Normalized (R i) := fun i => (shape i).1
  let G := fun i => prescribed (z.mean i) (R i)
  let S := OrthogonalSum.realize z.F z.mean R
  let sd : DiscreteTopology S := discrete z.F z.mono z.first z.last G
  let sl : IsZLattice ℝ S := OrthogonalSum.lattice z.F z.mono z.first z.last G
  let y : Profile S d := ⟨z.F,z.mono,z.first,z.last,OrthogonalSum.full z.F z.mono z.first G⟩
  refine ⟨S,sd,sl,y,realize_canonical z.F z.mono z.first z.last z.mean (z.increasing h) R norm,
    rfl,funext (realize_mean z.F z.mono z.first z.last z.mean R norm),?_⟩
  intro i
  have e : y.normalized i = R i := realize_shape z.F z.mono z.mean R norm i
  rw [e]
  exact (shape i).2

end Persistence.Profile
