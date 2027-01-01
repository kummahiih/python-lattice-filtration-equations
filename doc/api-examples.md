# Using the filtration API

[README](../README.md) · [API examples in the index](../INDEX.md#api-examples) · [Research chapters](../INDEX.md#research-chapters) · [Introduction](introduction.md)

Why does rank 2 disappear when one basis vector gets shorter?
[Run the default example](#install-and-run), then shorten the last vector
to create [tied slopes](#tied-slopes). Then use [a skew basis](#a-skew-basis)
to find a pair of equal lengths hidden in a four-dimensional example.

[Compare equations](#equations) · [Test persistence](#arithmetic-persistence) · [Check solver limits](#mathematics-and-exactness) · [Search and benchmarks](#symbolic-shortest-search-and-benchmarks) · [Verification](#tests-and-verification)

## Install and run

Python 3.10+ and Git are required. Installation uses a pinned commit of `python-category-equations`, SymPy 1.14.0 and `mpmath>=1.3.0` within SymPy’s supported range. On Linux or macOS, run these commands from the repository root.

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install .
python3 -m lattice_filtration_equations
python3 -m lattice_filtration_equations --gram '[[5,6],[6,8]]'
python3 -m unittest discover -s tests -v
```

On Debian/Ubuntu, install the `python3-venv` system package if virtual environment creation fails because `venv` or `ensurepip` is unavailable. On Windows PowerShell, create the environment with `py -3 -m venv .venv`, activate it with `.\.venv\Scripts\Activate.ps1`, and use `python -m` inside the activated environment. Run `deactivate` when finished.

The first command-line example uses the Gram matrix $\mathrm{diag}(1,4,16)$, i.e. an orthogonal basis with lengths 1, 2 and 4. The predicted filtration is

```text
L0 = 0
L1 = Z e1
L2 = Z e1 + Z e2
L3 = Z e1 + Z e2 + Z e3
```

Here the $`e_i`$ are coefficient vectors in the supplied basis. Their lengths depend on the Gram matrix. The successive quotient covolumes are 1, 2 and 4. Squared cumulative covolumes are 1, 1, 4 and 64.

## Tied slopes

Change the last diagonal entry from 16 to 4. The last two perpendicular
basis vectors now both have length 2, so they enter together.

```pycon
>>> from lattice_filtration_equations import canonical_filtration, filtration_equations
>>> stages = canonical_filtration([[1, 0, 0], [0, 4, 0], [0, 0, 4]])
>>> [stage.rank for stage in stages]
[0, 1, 3]
>>> print(filtration_equations(stages).chain)
C(L0) * C(L1) * C(L2)

```

`L2` labels the second nonzero stage. Its rank is 3.
[Chapter I, §2](worked-lattice-examples.md#2-see-why-a-filtration-is-canonical-rather-than-merely-a-flag)
tries inserting either of the tied axes first. Both choices split the
same block into two steps of equal slope. The canonical filtration
requires a strict increase.

## A skew basis

The second command-line example uses basis vectors of squared lengths
5 and 8. Their difference has squared length 1 and generates the first
nonzero stage.

```pycon
>>> from lattice_filtration_equations import canonical_filtration
>>> line = canonical_filtration([[5, 6], [6, 8]])[1]
>>> print(line.basis, line.det_squared)
((1, -1),) 1

```

[Chapter I, §4](worked-lattice-examples.md#4-a-non-coordinate-short-direction)
computes the projected quotient. Its generator has length 2. Now pair
this lattice with a copy scaled by 2. In [§5](worked-lattice-examples.md#5-a-rank-four-lattice-with-hidden-orthogonal-blocks),
a supplied change of basis reveals perpendicular directions of lengths
1, 2, 2 and 4. Each copy contributes one length-2 direction to the
[tied block](#tied-slopes). [Chapter II, §9](advanced-lattice-examples.md#9-select-the-canonical-chain-merging-equal-slopes-across-summands)
shows how to merge equal slopes when combining two filtrations.

## Equations

Return to the [default lattice](#install-and-run) with four stages.
`filtration_equations` builds three terms using `from_operator`.

```python
from lattice_filtration_equations import canonical_filtration, filtration_equations

stages = canonical_filtration([[1, 0, 0], [0, 4, 0], [0, 0, 16]])
e = filtration_equations(stages)
print(e.chain)
print(e.adjacent)
print(e.transitive)
assert e.chain_edges == e.adjacent_edges
```

Here are the three terms in [upstream notation](https://github.com/kummahiih/python-category-equations/blob/master/README.md), with the last one grouped for readability.

```text
chain      = C(L0) * C(L1) * C(L2) * C(L3)
adjacent   = C(L0)*C(L1) + C(L1)*C(L2) + C(L2)*C(L3)
transitive = C(L0)*C(L1,L2,L3) + C(L1)*C(L2,L3) + C(L2)*C(L3)
```

The code constructs the transitive term in expanded pairwise form. The grouped expression above has the same edges and exposed interfaces as the expanded term. For these ordinary terms, `+` unions connections and exposed interfaces. `*` creates directed connections. `evaluate()` calls the real connector callback to collect inclusion edges. For stages L0 through Lk (k >= 1), the actual upstream boundary properties are as follows.

| Term | `.sinks` (left interface) | `.sources` (right interface) | Directed edges |
| --- | --- | --- | --- |
| `chain` | L0 | Lk | L_i -> L_(i+1) |
| `adjacent` | L0, ..., L_(k-1) | L1, ..., Lk | L_i -> L_(i+1) |
| `transitive` | L0, ..., L_(k-1) | L1, ..., Lk | L_i -> L_j for i < j |

The upstream library names its exposed properties `.sinks` and `.sources` as shown. Distinguish them from the origin and destination of a directed edge passed to the connector. For k > 1, chain and adjacent have identical evaluated edge sets but different exposed interfaces, so they are not contextually equal. For k = 1, all three terms are contextually equal. Matching edge sets alone is not a valid rewrite criterion. `transitive` explicitly constructs all strict inclusion edges. The upstream library does not automatically compute graph closure. Node labels map to `Stage` objects containing the actual integer coefficient bases, squared covolumes and quotient ranks.

What if the edges carry maps? In [Chapter VII, §35](transformation-calculus.md#35-a-counterexample-graph-equality-does-not-prove-commutativity),
two expressions agree on edges and interfaces. The two-step route
multiplies by 2 and then 3, while the direct map multiplies by 5.
Checking that the diagram commutes requires comparing the maps.

## Arithmetic persistence

Given certified stages, which spans survive **every** intermediate lattice
between $mM$ and $M$? The boundary test is strict. Here the first gap
is exactly one bit, so some intermediate lattice can lose the line.

```pycon
>>> from lattice_filtration_equations import canonical_filtration, stage_persistence
>>> old = canonical_filtration(((1, 0, 0), (0, 4, 0), (0, 0, 100)))
>>> report = stage_persistence(old, modulus=2)
>>> report.guaranteed_ranks, report.vulnerable_ranks, report.block_ranks
((2,), (1,), (2, 1))
>>> report.max_guaranteed_modulus, report.verify(old, modulus=2)
(1, True)

```

The guaranteed plane splits the new problem into ranks two and one.
New stages may appear. This arithmetic replay assumes the original
flag is canonical. See [the witness and the exact cutoff](arithmetic-persistence.md#10-exact-certificates)
and [lift the new bases](arithmetic-persistence.md#an-executable-rank-four-reconstruction)
in a nonorthogonal rank-four example.

### Survival on a random prime chain

Use the same stages with a uniform complete chain. The first two grades
are lines separated by exactly the prime gap. The right drop must come
first. The third grade is separated by a guaranteed cut.

```pycon
>>> from lattice_filtration_equations import persistence_probability_bounds
>>> bounds = persistence_probability_bounds(old, prime=2)
>>> bounds.lower, bounds.upper, bounds.exact
(Fraction(1, 3), Fraction(1, 3), True)
>>> bounds.cubic_minimum_certified, bounds.verify(old, prime=2)
(True, True)

```

A true cubic flag certifies attainment of the lower bound. False leaves
the question open. The [count and complexity](extremal-persistence.md#10-exact-probability-certificates)
use exact rational comparisons. Long runs of vulnerable grades can
require exponential work.

## Mathematics and exactness

For a Euclidean lattice L, define the slope of a nonzero lattice M as $\log(\det M)/\mathrm{rank}(M)$, where det means covolume. We use the convention with increasing slopes (equivalently, decreasing slopes if one uses negative log covolume). The canonical filtration is the increasing chain of saturated sublattices with semistable orthogonal-projection quotients and strictly increasing successive slopes. Semistability means every nonzero sublattice has slope at least that of the whole lattice. Rank zero has covolume 1 by convention, as used for the initial stage L0 of a positive-rank filtration. The original solver does not accept a standalone rank-zero Gram matrix.

The original `canonical_filtration` function accepts a nonempty square symmetric Gram matrix with Python `int` entries (not booleans, floats or `Fraction` instances). The supported matrices must be positive definite. Empty input and invalid entries raise `ValueError`. Unsupported nonorthogonal shapes above rank two raise `NotImplementedError` after the initial input checks. The solver implements two exact cases.

1. **Orthogonal basis, arbitrary positive rank, positive integer diagonal.** Sort the squared lengths and group ties. For any rank-r sublattice with integer coefficient basis, Cauchy–Binet expresses its squared covolume as a sum of products of r squared axis lengths times squared integer minors. At least one minor is nonzero, so the covolume is no smaller than that of the r shortest axes. At a strict gap, their span is the unique minimizing rank-r subspace. Equal-length axes form a single semistable block. This gives exactly the canonical filtration.
2. **Arbitrary rank-two positive definite integer Gram matrix.** Gauss reduction finds a primitive shortest vector u with squared norm a. Let D be the Gram determinant. The line Zu is destabilizing exactly when $a^2\lt D$. If it is, the projected quotient has squared covolume $D/a$, which is strictly greater than a. Otherwise the full lattice is semistable, including equality, and no intermediate step is added. In the destabilizing case the line is unique. Two independent vectors with squared lengths a would generate a sublattice of squared covolume at most $a^2\lt D$, impossible. The returned rank-two basis is unimodular in the original coordinates.

All determinant and threshold computations use Python integers and fractions, not floating-point logarithms. A rank-r quotient's squared covolume is stored as a rational number. Its slope is $\log(d)/(2r)$, where $d$ is its squared covolume. The graph uses the actual filtration stages as nodes. The filtration arithmetic determines canonical stages, then the graph equations encode them. The separate [lazy incidence constructor](lazy-lattice.md) takes a category equation as input and evaluates its metric directly.

The separate `canonical_small_filtration` and `canonical_period_filtration` APIs also solve general positive definite rational Gram matrices up to rank three (subject to a certified enumeration budget). In [Chapter LXXXV on crystal filtrations](crystal-filtration.md#results), rutile has the same ranks as the [tied example](#tied-slopes), 0, 1, 3. In graphite the basal plane enters first, giving ranks 0, 2, 3.

General nonorthogonal canonical flag discovery in rank four or higher is not supported by these solvers, although special families admit exact symmetry certificates and supplied flags can be checked. Positive integer diagonal Gram matrices are supported at any positive rank by the original solver. This is not a general Harder–Narasimhan algorithm, a speedup claim, or a recreation of the paper's quantum sampler.

The orthogonal method takes $O(n^2)$ input inspection and $O(n\log n)$ sorting. The graph closure uses $O(k^2)$ explicit edges for k stages. Graph term construction may cost more due to upstream implementation details.

## Symbolic shortest search and benchmarks

What counts as short? In the [path example](#symbolic-shortest-path-search),
three edges cover less distance than two. In the [vector example](#symbolic-shortest-vector-search),
directions can cancel, as they did in the [skew basis](#a-skew-basis).

### Symbolic shortest-path search

[**CVIII — Illustrated shortest-path tutorial**](symbolic-shortest-path.md) — a runnable category-equation search that minimizes geometric distance, with lattice pictures, Mermaid diagrams and unit-tested optimality certificates.

```bash
python3 -m lattice_filtration_equations.symbolic_shortest_path
```

### Symbolic shortest-vector search

[**Illustrated shortest-vector tutorial (paper-aligned)**](symbolic-shortest-vector.md) — signed category-equation proposals, geometric cancellation and globally verified Euclidean minima, with pictures and Mermaid diagrams.

```bash
python3 -m lattice_filtration_equations.symbolic_shortest_vector
```

### Benchmarks and lightweight certificates

[**Benchmark subpage**](benchmarks.md) — matched shortest-path and shortest-vector comparisons, commands, exact certificates, timing, memory and work-count protocols.

**Python example sources** · [`__main__.py`](../src/lattice_filtration_equations/__main__.py) · [`symbolic_shortest_path.py`](../src/lattice_filtration_equations/symbolic_shortest_path.py) · [`symbolic_shortest_vector.py`](../src/lattice_filtration_equations/symbolic_shortest_vector.py)

## Tests and verification

- Exact arithmetic tests cover equal slopes, noncoordinate shortest vectors, stable lattices, invalid input and a brute-force rank-two cross-check.
- Graph integration tests check evaluated edges, exposed interfaces, contextual inequality of multi-step chain and adjacent terms, and equality of grouped and expanded transitive terms. A single-step filtration is also checked.
- GitHub Actions checks Python 3.10 and 3.12, dependencies and the Lean build. See [verification coverage](quality-control.md#verification-coverage) for the example commands, chapter doctests and separate kernel checks, and [CI runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions) for results.
