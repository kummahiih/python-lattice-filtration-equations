import Persistence.PairLaw
import Persistence.OrthogonalSum

/-! Actual two-grade extremal examples in a common Euclidean space.
The right shape and basis are arbitrary and the pair is fixed before
the prime and the deletion history are chosen. -/
noncomputable section
namespace Persistence.Pair
open Module Submodule Adaptation OrthogonalSum FiniteIncidence LatticeFiltration
open PrimeFlags (Count)

abbrev Ambient (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))

private def line (k : ℕ) : Submodule ℝ (Ambient k) :=
  ℝ ∙ (EuclideanSpace.basisFun (Fin (k+1)) ℝ 0)

def flag (k : ℕ) : Fin 3 → Submodule ℝ (Ambient k) := ![⊥,line k,⊤]

private theorem line_rank (k : ℕ) : finrank ℝ (line k) = 1 :=
  finrank_span_singleton ((EuclideanSpace.basisFun (Fin (k+1)) ℝ).orthonormal.ne_zero 0)

private theorem increasing {k : ℕ} (hk : 0 < k) : StrictMono (flag k) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact bot_lt_iff_ne_bot.mpr (fun e => Nat.one_ne_zero
      ((line_rank k).symm.trans (Submodule.finrank_eq_zero.mpr e)))
  apply lt_top_iff_ne_top.mpr
  intro e
  have d := line_rank k
  rw [show line k = ⊤ from e,finrank_top,finrank_euclideanSpace_fin] at d
  omega

private theorem widths (k : ℕ) :
    finrank ℝ (piece (flag k) 0) = 1 ∧ finrank ℝ (piece (flag k) 1) = k := by
  have lo := block_rank (show (⊥ : Submodule ℝ (Ambient k)) ≤ line k from bot_le)
  have hi := block_rank (show line k ≤ ⊤ from le_top)
  rw [finrank_bot,Nat.add_zero,line_rank] at lo
  rw [line_rank,finrank_top,finrank_euclideanSpace_fin] at hi
  exact ⟨lo,Nat.add_right_cancel hi⟩

private def two {P : Fin 2 → Sort*} (a : P 0) (b : P 1) (i : Fin 2) : P i :=
  Fin.cases a (fun j => Fin.cases b (fun t => Fin.elim0 t) j) i

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Submodule ℤ E} [DiscreteTopology S] [IsZLattice ℝ S] {k : ℕ}

private def place (b : Basis (Fin k) ℤ S) : E ≃ₗᵢ[ℝ] (piece (flag k) 1) := by
  have r : finrank ℝ E = finrank ℝ (piece (flag k) 1) := by
    rw [(widths k).2,← ZLattice.rank ℝ S,finrank_eq_card_basis b,Fintype.card_fin]
  exact ((stdOrthonormalBasis ℝ E).reindex (finCongr r)).repr.trans
    (stdOrthonormalBasis ℝ (piece (flag k) 1)).repr.symm

/-- A cubic line and the prescribed normalized lattice, with exact
canonical profile, means and survival law on index-prime walks. -/
theorem ambient (b : Basis (Fin k) ℤ S) (norm : Normalized S) (hk : 0 < k)
    {gap : ℝ} (pos : 0 < gap) :
    ∃ (M : Submodule ℤ (Ambient k)) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (z : Profile M 2) (e : E ≃ₗᵢ[ℝ] (z.piece 1)),
      z.F = flag k ∧ z.Exact ∧ z.width 0 = 1 ∧ z.width 1 = k ∧
      z.mean 0 = 0 ∧ z.mean 1 = gap ∧
      z.normalized 0 = Cubic.cube _ ∧ z.normalized 1 = image e S ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), Count (Profile.survivors M p) n ↔
        Count (PrimeFlags.AmbientEvent (prime p) (passes b gap p)) n := by
  let e := place b
  have maps := maps_image e S
  let := maps.discrete
  let R : ∀ i : Fin 2, Submodule ℤ (piece (flag k) i) :=
    two (Cubic.cube _) (image e S)
  let : ∀ i, DiscreteTopology (R i) :=
    two (show DiscreteTopology (Cubic.cube (piece (flag k) 0)) from inferInstance)
      maps.discrete
  let : ∀ i, IsZLattice ℝ (R i) :=
    two (show IsZLattice ℝ (Cubic.cube (piece (flag k) 0)) from inferInstance)
      (maps.lattice (N:=image e S))
  have normal : ∀ i, Normalized (R i) :=
    two (Cubic.cube_normalized _) (maps.normalized norm)
  let μ : Fin 2 → ℝ := ![0,gap]
  have inc : StrictMono μ := Fin.strictMono_iff_lt_succ.mpr fun i => by
    rw [Fin.eq_zero i]
    exact pos
  let G := fun i => prescribed (μ i) (R i)
  have strict := increasing hk
  let M := OrthogonalSum.realize (flag k) μ R
  let disc : DiscreteTopology M := discrete _ strict rfl rfl G
  let lat : IsZLattice ℝ M := lattice _ strict rfl rfl G
  let z : Profile M 2 := ⟨flag k,strict,rfl,rfl,full _ strict rfl G⟩
  have exact : z.Exact := realize_canonical _ strict rfl rfl μ inc R normal
  have mean (i) : z.mean i = μ i := realize_mean _ strict rfl rfl μ R normal i
  have right : z.normalized 1 = image e S := realize_shape _ strict μ R normal 1
  refine ⟨M,disc,lat,z,e,rfl,exact,(widths k).1,(widths k).2,mean 0,mean 1,
    realize_shape _ strict μ R normal 0,right,?_⟩
  exact law z exact (widths k).1 b norm (e:=e) (by rwa [right])
    (by rw [mean,mean]; exact sub_zero gap) pos

end Persistence.Pair
