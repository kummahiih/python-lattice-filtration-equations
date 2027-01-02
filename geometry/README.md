# Euclidean persistence proofs

Start with the [CCXXIX matrix](../doc/arithmetic-verification.md#current-results) and the [CCXXX matrix](../doc/extremal-verification.md#changes-since-the-baseline). The matrices distinguish original results, general proofs, finite counting, conditional applications and examples. The principal entry point for the universal threshold is [Finiteness.lean](Persistence/Finiteness.lean), theorem `Persistence.persistence`.

## Model

The root project stays on Lean 4.34.0 with no external Lake packages. This directory is a separate project on the same toolchain. It imports the root counting proofs through a local path and pins Mathlib for real inner product spaces, integer modules, determinants, measure and logarithms. See the [dependency review](../doc/vulnerability-assessment.md#isolated-persistence-proofs). There is no Python bridge.

- [Geometry](Persistence/Geometry.lean) works in a finite-dimensional real inner product space with its Borel structure. The lattice is a discrete integer submodule spanning the ambient space. `Full M U` is rationality with respect to the lattice. `sect` intersects with the real subspace. `slice` views the result inside the subspace so that `vol` uses its intrinsic Euclidean measure. `gram_vol` identifies the Gram determinant with the square of this covolume. A primitive rank-one step and induction give `compare` and `submodular`.
- [Universal](Persistence/Universal.lean) uses lower supporting lines of the rank versus base-two log covolume polygon. `Vertex` requires support at two different prices. The optimization is over all rational subspaces. No optimizer, list of stages, exact metric encoding or second lattice is given to `persistence`. In [Finiteness](Persistence/Finiteness.lean), bounded sections are counted by passing to one-higher-dimensional spans and bounding the integer coefficients of hyperplane kernels.
- [SmithBounds](Persistence/SmithBounds.lean) bounds every nested cost increment. [SmithOrbit](Persistence/SmithOrbit.lean) constructs the simultaneous adverse placement and [SmithUniform](Persistence/SmithUniform.lean) gives uniform semistability for fixed factors. [Relative](Persistence/Relative.lean) constructs the Smith diagonal and both matchings from commensurable lattices. [EscapeSupport](Persistence/EscapeSupport.lean) gives both nearest-loss formulas.
- [PartialWalkTuple](Persistence/PartialWalkTuple.lean) counts prescribed partial histories in the original lattice. [FirstLossBound](Persistence/FirstLossBound.lean) proves the geometric upper bound for the probability radius without assuming attainment.
- [Quotient](Persistence/Quotient.lean) embeds projected lattices back in the original space. Full sections of a projected lattice are automatically within the projected block. [Splice](Persistence/Splice.lean) proves the inverse-image correspondence. [Boundary](Persistence/Boundary.lean) uses lists of cuts with separate start and next arguments. The last cut must be the whole space. The reconstructed output is the set of spans, with order determined by inclusion. [NoExtras](Persistence/NoExtras.lean) tests equality without refinements.
- Read [prime flags](../doc/prime-flags.md) and [adaptive changes](../doc/adaptive-flags.md) for the finite experiment. [Chains](Persistence/Chains.lean) defines `Split.Walk` directly on embedded submodules using relative index. [Survival](Persistence/Survival.lean) counts surviving chains at a single cut. Its `Allowed` predicate tests actual projected supporting prices at every prefix. It makes no probabilistic assumption.
- [StageLaw](Persistence/StageLaw.lean) lifts the integral coordinates of all projected blocks together. [MarkedLaw](Persistence/MarkedLaw.lean) proves the rational word law and survival average over actual lattice walks. [Factorization](Persistence/Factorization.lean) gives independence on local clocks and the survival product at guaranteed cuts.
- [MeanBounds](Persistence/MeanBounds.lean) bounds survival on actual walks by the reverse order, the mean tests and avoidance of vulnerable pairs. [HyperplaneBound](Persistence/HyperplaneBound.lean) proves the sharp hyperplane inequality and its equality configuration in every rank at least two.
- [ObstructionWall](Persistence/ObstructionWall.lean) gives the exact loss at the Gram deformation wall on actual index-prime walks. [WallLoss](Persistence/WallLoss.lean) identifies the additional failures on common histories. [SimplexPayment](Persistence/SimplexPayment.lean) bounds the column concentration forced by an index-paying cubic failure.
- [MeanEqualities](Persistence/MeanEqualities.lean) proves the three local equality criteria. [Complement](Persistence/Complement.lean) supplies the adjacent and whole-cut fractions. [SimplexFreeAmbient](Persistence/SimplexFreeAmbient.lean) gives strict total simplex loss under the index cutoff and a strict word for every prime.
- [ProbabilityCertificate](Persistence/ProbabilityCertificate.lean) validates and replays a finite reference calculation using the full joint flag tables. `Persistence.Replay.verify_sound` binds it to a canonical profile.
- [FourSpace](Persistence/FourSpace.lean) and [Obstruction](Persistence/Obstruction.lean) prove CCXXX §5.1 over the integers, rationals and residue fields. [FullFamily](Persistence/FullFamily.lean) gives §5.2. The sharp examples are in [Sharpness](Persistence/Sharpness.lean).
- [GeometricIncidence](Persistence/GeometricIncidence.lean) derives the hypothesis for adaptive changes. [Minimum](Persistence/Minimum.lean) proves the same-history coupling and the cubic minimum for the modified endpoint experiment on normalized grades. [Maxima](Persistence/Maxima.lean) characterizes equality in total counts by full incident lists and their two separate maxima.
- [AmbientMinimum](Persistence/AmbientMinimum.lean) constructs the rescaled cubic competitor in the original space. `Persistence.Profile.local_minimum` and `Persistence.Profile.ambient_probability` compare the original walks and characterize equality for the selected local tests and for survival, respectively.

## Reproduction

Run from the repository root with the pinned toolchain. The cache step is optional if building dependencies from source.

```bash
lake build
ci/check_persistence.sh root
(cd geometry && lake exe cache get Mathlib.Algebra.Module.ZLattice.Covolume Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.InnerProductSpace.GramMatrix Mathlib.Algebra.Field.ZMod Mathlib.LinearAlgebra.BilinearForm.DualLattice)
ci/check_persistence.sh geometry
```

[The audit](../ci/PersistenceAudit.lean) checks every declaration originating in a local module in the import closure. It uses `Lean.collectAxioms` transitively and allows only `propext`, `Classical.choice` and `Quot.sound`. Local axioms and unexpected unsafe or partial definitions fail the audit. The exception for compiler-generated partial companions requires the matching safe definition in the same module. The script replays each identified proof module with `leanchecker` and checks its name in the output. A temporary theorem using an indirect compiler evaluation axiom must produce the expected rejection. The project umbrella only imports modules. Mathlib and Lean imports are part of the trusted build environment.

For a focused check run `cd geometry`, then `lake env leanchecker -v Persistence.Finiteness`. To inspect statements in a local Lean file use `import Persistence` and `#check Persistence.persistence`, `#check Persistence.uniform_flag`, `#check Persistence.Split.surviving_fiber` or `#print axioms Persistence.Counting.cheap_sections`.

## Scope of a paper

A focused manuscript on the complete modulus interval and its Euclidean foundations is a candidate for independent statement review and clean-room replay. The combined chapters are **not ready** for a claim of full verification. The pending work includes the shape chamber results, general quotient histories, the all-prime simplex comparison, the exact transition and eventual rigidity, and the optimized probability algorithm. No external estimates, software correctness or certification status should be inferred from these builds.

The determinant calculation in `gram_vol` adapts [SpherePack, SecSubmodAux2.lean](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmodAux2.lean) to the ambient section basis and this toolchain. See [the retained Apache 2.0 license](UPSTREAM-LICENSE).
