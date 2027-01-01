import LatticeFiltration.ArithmeticPersistence
import LatticeFiltration.ExtremalPersistence
import LatticeFiltration.AdaptiveFlags
import LatticeFiltration.PrimeFlags
import LatticeFiltration.FlagRepresentatives
import LatticeFiltration.NeuralCertified
import LatticeFiltration.NeuralReach
import LatticeFiltration.NeuralScan
import LatticeFiltration.NeuralWitness
import LatticeFiltration.NeuralAlgorithm
import LatticeFiltration.NeuralCalibration
import LatticeFiltration.NeuralGap
import LatticeFiltration.NeuralHierarchy
import LatticeFiltration.NeuralOrthogonal
import LatticeFiltration.NeuralPrecision
import LatticeFiltration.NeuralPruning
import LatticeFiltration.NeuralSensitivity
import LatticeFiltration.NeuralSharpness
import LatticeFiltration.NeuralSigns
import LatticeFiltration.GramFloor
import LatticeFiltration.SharedObstructions
import LatticeFiltration.ObservationRecovery
import LatticeFiltration.RootCollisions
import LatticeFiltration.ShortSeparators
import LatticeFiltration.ObservationDecisions
import LatticeFiltration.PrimitiveSlopes
import LatticeFiltration.RecordTorsion
import LatticeFiltration.ConditionalOverlap
import LatticeFiltration.ProjectionBudget
import LatticeFiltration.OrbitOverlap
import LatticeFiltration.AttachmentMoments
import LatticeFiltration.LayerCrossing
import LatticeFiltration.PlanarBisectors
import LatticeFiltration.PlanarConorms
import LatticeFiltration.ShiftedSections
import LatticeFiltration.LocalDegrees
import LatticeFiltration.GlueExtension
import LatticeFiltration.FullSections
import LatticeFiltration.TensorGrades
import LatticeFiltration.SampledFilter
import LatticeFiltration.FilterWiring
import LatticeFiltration.FilterSynthesis
import LatticeFiltration.StreamEquations
import LatticeFiltration.StreamDenominator
import LatticeFiltration.ArithmeticRewrites
import LatticeFiltration.BlockEquations
import LatticeFiltration.BlockCharacters
import LatticeFiltration.BlockInverse
import LatticeFiltration.AdditiveRewrites
import LatticeFiltration.Sieve.TensorReadout
import LatticeFiltration.Sieve.TensorMeans
import LatticeFiltration.Sieve.TensorDiagonal
import LatticeFiltration.TensorAlternative
import LatticeFiltration.TensorGapSigns
import LatticeFiltration.TensorCancellation
import LatticeFiltration.TensorSubgrids
import LatticeFiltration.TensorFilters
import LatticeFiltration.QuantumSupports
import LatticeFiltration.TiedRoots.Examples
import LatticeFiltration.SelectionFibers
import LatticeFiltration.ComponentRoots
import LatticeFiltration.ContextDeterminants
import LatticeFiltration.CountEquations
import LatticeFiltration.RoundedRoots
import LatticeFiltration.PopulationCounts
import LatticeFiltration.FiltrationWords
import LatticeFiltration.FilterArrows
import LatticeFiltration.DiscardRoots
import LatticeFiltration.LocalExpressions
import LatticeFiltration.WordOrigins
import LatticeFiltration.ContactGraphs
import LatticeFiltration.SieveBands
import LatticeFiltration.SieveRadius
import LatticeFiltration.SievePeriods
import LatticeFiltration.QuantumSieve
import LatticeFiltration.SubsetGaps
import LatticeFiltration.SupportAlternation
import LatticeFiltration.SupportFourier
import LatticeFiltration.SupportInterpolation
import LatticeFiltration.SupportQuadrature
import LatticeFiltration.SupportObstruction
import LatticeFiltration.SupportPrice
import LatticeFiltration.SupportRigidity
import LatticeFiltration.SupportGram
import LatticeFiltration.SupportScope
import LatticeFiltration.DivisibilityWalk
import LatticeFiltration.DivisibilityFinite
import LatticeFiltration.DivisibilityMinimum
import LatticeFiltration.HubEquation
import LatticeFiltration.Switches
import LatticeFiltration.Sieve.MeanSquare
import LatticeFiltration.Sieve.RootFlag
import LatticeFiltration.Sieve.RootTower
import LatticeFiltration.Sieve.CriticalScale
import LatticeFiltration.Sieve.ShuklaVedula
import LatticeFiltration.Sieve.Walker
import LatticeFiltration.Claims
import LatticeFiltration.Sieve.Equation
import LatticeFiltration.Sieve.Capacity
import LatticeFiltration.Sieve.Stages
import LatticeFiltration.Sieve.Amplitude
import GraphAlgebra
import Std.Tactic

/-! Exact arithmetic for the rank-two graph embedding.
The Gram entries use counts: common c and exclusive x,y, with positive
regularizer r. This formalizes a local certificate, not a general
Harder–Narasimhan existence theorem or the Gauss reduction algorithm. -/

namespace LatticeFiltration

structure PairGram where
  aa : Int
  ab : Int
  bb : Int

def pairGram (c x y r : Nat) : PairGram :=
  ⟨(c : Int) + x + r, c, (c : Int) + y + r⟩

def normSq (g : PairGram) (u v : Int) : Int :=
  g.aa * u * u + 2 * g.ab * u * v + g.bb * v * v

def determinant (g : PairGram) : Int := g.aa * g.bb - g.ab * g.ab

def destabilizing (g : PairGram) (u v : Int) : Prop :=
  normSq g u v * normSq g u v < determinant g

/-- Difference direction length is symmetric difference plus twice the
regularizer. The shared neighborhood cancels exactly. -/
theorem difference_norm (c x y r : Nat) :
    normSq (pairGram c x y r) 1 (-1) = (x : Int) + y + 2 * r := by
  simp [normSq, pairGram]
  omega

theorem difference_positive (c x y r : Nat) (hr : 0 < r) :
    0 < normSq (pairGram c x y r) 1 (-1) := by
  rw [difference_norm]
  omega

/-- The concrete Gram matrix from the executable Python documentation. -/
theorem example_gram :
    pairGram 6 1 1 1 = ⟨8, 6, 8⟩ := by rfl

theorem example_norm :
    normSq (pairGram 6 1 1 1) 1 (-1) = 4 := by decide

theorem example_det : determinant (pairGram 6 1 1 1) = 28 := by decide

theorem example_destabilizing : destabilizing (pairGram 6 1 1 1) 1 (-1) := by
  unfold destabilizing
  decide

/-- A contrasting pair with only one common destination. -/
theorem example_not_destabilizing :
    ¬ destabilizing (pairGram 1 1 1 1) 1 (-1) := by
  unfold destabilizing
  decide

/-- A rank-two quotient has squared covolume D/a. Express the strict
slope comparison by the exact cross-multiplied inequality (a > 0),
without requiring rational logarithms. -/
theorem example_strict_quotient_order :
    4 * (4 : Int) < determinant (pairGram 6 1 1 1) := by decide

end LatticeFiltration
