#!/usr/bin/env bash
# Run from a clean checkout with the pinned Lean toolchain.
set -euo pipefail

case "${1:-all}" in
  all)
    "$0" root
    "$0" geometry
    ;;
  root)
    echo "Build formalization"
    lake build
    echo "Checking the layer compression and hierarchy proofs"
    for module in Algorithm Hierarchy Sensitivity Pruning Sharpness Gap Orthogonal Signs Calibration Precision
    do
      lake env leanchecker -v "LatticeFiltration.Neural$module"
    done
    echo "Checking the grouped pruning proof and its dependencies"
    for module in Cost GroupFlag Refit Transfer Refinement Volume Buckets Reach Scan Witness Certified
    do
      lake env leanchecker -v "LatticeFiltration.Neural$module"
    done
    lake env lean paper/neural-pruning/Audit.lean
    echo "Checking the sampled filter lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.SampledFilter
    echo "Checking the DSP II feedback, wiring and cascade lemmas"
    lake env leanchecker -v LatticeFiltration.FilterEquations LatticeFiltration.FilterWiring LatticeFiltration.FilterSynthesis
    echo "Checking the DSP III character, lifting and denominator lemmas"
    lake env leanchecker -v LatticeFiltration.StreamEquations LatticeFiltration.StreamDenominator
    echo "Checking DSP IV arithmetic rewrite guards and obstruction"
    lake env leanchecker -v LatticeFiltration.ArithmeticRewrites
    echo "Checking DSP V block equations, characters, inverse and additive rewrites"
    lake env leanchecker -v LatticeFiltration.BlockEquations LatticeFiltration.BlockCharacters LatticeFiltration.BlockInverse LatticeFiltration.AdditiveRewrites
    echo "Checking the divisibility walk modules in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.DivisibilityFinite LatticeFiltration.DivisibilityWalk LatticeFiltration.DivisibilityMinimum
    echo "Checking the sieve equations and degree switches in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.HubEquation LatticeFiltration.Switches
    echo "Checking the quantum support lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.QuantumSupports LatticeFiltration.OrbitOverlap
    echo "Checking observation and cutoff recovery lemmas"
    lake env leanchecker -v LatticeFiltration.TiedRoots.Harmonic LatticeFiltration.ObservationRecovery LatticeFiltration.RootCollisions
    echo "Checking short separators, decisions, integer sums and averaging"
    lake env leanchecker -v LatticeFiltration.ShortSeparators LatticeFiltration.ObservationDecisions LatticeFiltration.RecordTorsion LatticeFiltration.ConditionalOverlap
    echo "Checking primitive slopes, integer synthesis and trace bounds"
    lake env leanchecker -v LatticeFiltration.PrimitiveSlopes LatticeFiltration.ProjectionBudget
    echo "Checking selection with relative costs"
    lake env leanchecker -v LatticeFiltration.SharedObstructions LatticeFiltration.GramFloor
    echo "Checking the sieve tensor lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.Sieve.TensorReadout LatticeFiltration.Sieve.TensorMeans LatticeFiltration.Sieve.TensorDiagonal
    echo "Checking the tensor grade lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.TensorGrades
    echo "Checking the full section and index lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.FullSections
    echo "Checking the finite glue extension lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.GlueExtension
    echo "Checking the local degree ledger lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.LocalDegrees
    echo "Audit and replay arithmetic and extremal persistence"
    ci/check_persistence.sh
    echo "Checking the shifted profiles and common lift lemmas in the Lean kernel"
    lake env leanchecker -v LatticeFiltration.ShiftedProfiles LatticeFiltration.ShiftedSections
    echo "Checking planar bisectors, polygon moments and conorm recovery"
    lake env leanchecker -v LatticeFiltration.PlanarBisectors LatticeFiltration.PlanarMoments LatticeFiltration.PlanarConorms
    echo "Checking layer comparisons and attachment moments"
    lake env leanchecker -v LatticeFiltration.LayerCrossing LatticeFiltration.AttachmentMoments
    ;;
  geometry)
    (cd geometry && lake exe cache get Mathlib.Algebra.Module.ZLattice.Covolume Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.InnerProductSpace.GramMatrix Mathlib.Algebra.Field.ZMod Mathlib.LinearAlgebra.BilinearForm.DualLattice)
    ci/check_persistence.sh geometry
    ;;
  *) echo "usage: $0 [all|root|geometry]" >&2; exit 2 ;;
esac
