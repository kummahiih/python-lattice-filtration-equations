# CVI — Comparative performance of symbolic geometric search

[Back to README](../README.md#symbolic-shortest-vector-search) ·
[Illustrated SVP tutorial](symbolic-shortest-vector.md)

This experiment measures the classical exact rank-two objective
in the [pinned paper definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean),
not graph routes, the paper's quantum algorithm, or cryptographic
instances. All cases are fixed tiny pedagogical Gram matrices.
There is no general solver or performance guarantee.

## Matched experiment

All five methods start with the same already constructed Lattice
object and seek a shortest nonzero integral vector, not all higher
successive minima.

| Method | Construction | Verification |
| --- | --- | --- |
| enum-units | CII certified box, coordinate units as seed, streaming minimum | Re-enumerate |
| enum-pairs | Same box method, also seed signed pair sums | Re-enumerate |
| gauss | Classical exact rank-two Gauss reduction | Check a reduced unimodular basis |
| symbolic | Signed category equation, CIV synthesis and CV refinement | Replay raw geometry certificate |
| lightweight | Same signed category equation, direct first-minimum bound (CVII) | Replay grid and optional PSD inequality |

The enumeration uses the minimum seed norm, not the maximum
basis norm needed to compute all successive minima. The pair
seed is an important control for proposal quality. It is not
a fully optimized enumeration implementation. The symbolic
method also constructs the category graph within the timed
operation and internally derives higher-rank information needed
by the current checker. If its selected proposal misses the
global optimum, retain the interval and do not compare it as
an exact solution.

The Gauss verifier checks a unimodular pair a,b with
$A=q(a)\le B=q(b)$ and $2\lvert\langle a,b\rangle\rvert\le A$.
For any nonzero integral pair (x,y),

```math
q(xa+yb)\ge A(x^2+y^2-\lvert xy\rvert)\ge A.
```

Thus this baseline has a cheap independent optimality check as
well as a discovery algorithm.

## Fixed controls

The diagonal, hexagonal and oblique tutorial cases are accompanied
by the rank-two family with diagonal M+1 and off diagonal M,
for M=10,100,1000. Their squared norm is

```math
q(x,y)=x^2+y^2+M(x+y)^2.
```

The difference vector attains 2. A nonzero integer pair
with x+y nonzero has squared norm at least M+1, so for the
chosen M values the minimum is 2. The last case, Gram
((5,13),(13,34)), has a shortest vector outside the signed
unit/pair proposal list. Report the resulting interval, even
though the exact baselines solve the instance.

Deterministic box sizes illustrate the distinction between a
representation/search-space benefit and a runtime benefit:

| M | Unit-seeded box points | Pair-seeded box points |
| ---: | ---: | ---: |
| 10 | 25 | 9 |
| 100 | 225 | 9 |
| 1000 | 2025 | 9 |

Both enumeration variants identify opposite signs and exclude zero.
In particular, at M=1000 the unit-seeded box has 1012 eligible
sign representatives while the pair-seeded box has 4.
This is a candidate-count observation, not a wall-clock speedup.
The equal pair seed is available to conventional enumeration too.

## Measurement protocol

```bash
python -m lattice_filtration_equations.svp_benchmark --repeat 5
python -m lattice_filtration_equations.svp_benchmark --repeat 5 --json
python -m unittest discover -s tests -p test_svp_benchmark.py -v
```

For each case and method, warm up once, then record median
construction and additional verification wall-clock nanoseconds.
Construction includes all checks already performed by the public
API, so verification is an additional separate replay. Python
allocation peaks from tracemalloc are measured in separate passes
to avoid timing its instrumentation. These peaks are not process
RSS and exclude native allocations outside tracemalloc. The
instrumented count of calls to distance_squared includes proposal,
basis and replay calls through the current participating module
aliases, but does not count Gram/PSD/matrix arithmetic or all other
work. The box point count and explicit symbolic proposal count
are different quantities and are not directly interchangeable.
Gauss iteration count is reported separately.

The JSON output records the environment and separate timing,
memory and call-count fields. CI prints a run on both Python
versions after dependency integrity/audit checks; CI runners
are shared and absolute timings may vary. Tests verify results,
output schema and deterministic work counts, never speed thresholds.
No performance comparison is claimed without actual timing output.
There is no general high-rank or cryptographic extrapolation.

```pycon
>>> from lattice_filtration_equations.svp_benchmark import benchmark_cases, enumerate_shortest, gauss_shortest
>>> L = benchmark_cases()[5]
>>> plain, seeded = enumerate_shortest(L), enumerate_shortest(L, pair_seed=True)
>>> plain.candidates, seeded.candidates
(2025, 9)
>>> plain.squared_length == seeded.squared_length == gauss_shortest(L).squared_length == 2
True

```

No new dependency or local Lean theorem is introduced. Actual
browser-rendered Markdown and the printed paper were not independently
inspected.


The [CVII lightweight extension](lightweight-svp.md) adds the fifth method without changing the matched cases or baselines.

**Python example source:** [`svp_benchmark.py`](../src/lattice_filtration_equations/svp_benchmark.py)
