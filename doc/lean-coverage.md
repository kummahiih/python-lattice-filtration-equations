# Lean coverage report

[All chapters and proof modules](../lean/README.md) · [CCXXIX current results](arithmetic-verification.md#current-results) · [CCXXX current results](extremal-verification.md#changes-since-the-baseline) · [Python verification](quality-control.md#verification-coverage)

**Arithmetic persistence, Chapters CCXXIX and CCXXX.** Lean now proves that an actual normalized Euclidean lattice attains the geometric minimum $\rho(n)$ in every rank bound $n\ge2$. The cube loses at that allowance whenever $n\rho(n)\lt\log_2 p$. Whether it always remains minimizing at every smaller allowance for the stated large primes is still open in Lean.

For the wider repository, the [Lean proof map](../lean/README.md) records the graph algebra, filtration, digital filter and other chapter results and their assumptions. The [comparison with external lattice work](lean-lattice-coverage.md) has its own historical baseline. The table below tracks the two persistence chapters.

## Coverage by claim

Each entry describes the scope of the checked statements. The linked matrices give the quantifiers, hypotheses and proof files. Their current results supersede the historical baseline tables.

| Chapter | Proved in Lean | Remaining scope |
| --- | --- | --- |
| [CCXXIX §§2–4, 7](arithmetic-verification.md#smith-placements-and-relative-position) | Separation, the full modulus interval, Smith placements, both escape formulas, relative price matchings and uniform flag criteria. | Further metric and relative-position extensions beyond the specified matchings. |
| [CCXXIX §§5–6, 9](arithmetic-verification.md#partial-walks) | Prime-chain law on actual walks, marked-block factorization, weighted extensions, mean bounds and prescribed partial-walk counts. | Conditional partial-flag laws, general finite quotient histories and further disjoint-pair identities. |
| [CCXXIX §8](arithmetic-verification.md#shape-extrema) | Shape extrema, near-threshold adaptation and finite vector coordinates given a bounded integral basis. First-loss configurations supply such a basis. | Effective charts for arbitrary grades, saturated exterior data, semialgebraic chambers and a decision procedure. |
| [CCXXX §§3–7](extremal-verification.md#changes-since-the-baseline) | Circuits, the sharp hyperplane theorem in ranks at least two, deformation loss, the four-space comparison, cubic equality criteria and the simplex obstruction for every prime. | The §7 proof uses a different count. Individual intermediate estimates in the chapter require separate review. |
| [CCXXX §8](extremal-verification.md#conditional-comparison-below-the-minimum) | Cheap-section count and injectivity, compact attainment, endpoint failure, conditional replacement for full lists and bounds on higher-rank hits on both sides. | Compare the savings from a missing line with hits on the same flag, then deduce the unrestricted reverse bound. |
| [CCXXX §9](extremal-verification.md#rigidity-and-the-geometric-interval) | Uniform growth of active support, rigidity at projected rank one, and uniqueness of the plane at equality. | Exclude higher projected rank eventually. The positive geometric interval depends on that exclusion. Probability minimizers and their persistence still need proof. |
| [CCXXX §10](extremal-verification.md#probability-certificate) | Soundness and completeness of the exhaustive reference calculation. | Optimized joint tables, finite differences, prefix recurrences, assembly, early exits and equivalence to the reference calculation. Python correctness is separate. |

## How to read the first-loss result

- [`rho_minimum` and `endpoint`](../geometry/Persistence/FirstLossAttainment.lean) give a least geometric price and an actual probability counterexample there. The prime bound $p\gt32nB_n^2$ suffices for the endpoint.
- [`full_minimum`](../geometry/Persistence/FirstLossConditioning.lean) uses $0\le\delta\lt\rho(n)$ and $m\delta\lt\log_2 p$ in each positive grade rank $m\le n$. Every selected incident side above rank two must have a full list of short lines. For survival of just the marked spans, form blocks between marks first.
- [`geometric_alternative_eventually`](../geometry/Persistence/FirstLossInterval.lean) retains the quantifier over all sufficiently large ranks. The explicit bound 67108864 applies to a scalar inequality alone. It gives no onset rank for geometric rigidity.

## Reproducing the checks

Use the [pinned build and cache instructions](../geometry/README.md) and the [CI workflow](../.github/workflows/tests.yml). The root project uses Lean 4.34.0. The isolated geometry package pins Mathlib and imports the root counting proofs.

```bash
lake build
ci/check_persistence.sh root
ci/check_persistence.sh geometry
```

The persistence targets at this revision cover 14 root modules and 197 geometry modules. The [audit](../ci/PersistenceAudit.lean) follows local imports and transitive axiom dependencies. It permits `propext`, `Classical.choice` and `Quot.sound`. The [check script](../ci/check_persistence.sh) replays each identified module in the kernel and requires rejection of a hidden native evaluation axiom. Module counts measure replay scope. They do not measure the fraction of a manuscript proved.

A successful replay checks the formal statements. Independent review must still match them to the manuscript, verify the scope of external inputs and reproduce the build in a clean environment. A claim of independent verification of the combined chapters would be premature.
