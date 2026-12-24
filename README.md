# Canonical lattice filtration equations

A Python research library for exact lattice geometry and symbolic category equations, built on [python-category-equations](https://github.com/kummahiih/python-category-equations). It provides canonical lattice filtrations, typed lattice maps, symbolic incidence metrics, compressed shortest-vector and quotient computations, and geometric models of crystals, quasicrystals and music.

The filtration work is inspired by Anthropic's November 2026 [lattice research](https://github.com/anthropics/formal-math/tree/main/lattices). This is classical mathematical software, not an implementation of its quantum algorithm or a cryptographic attack.

**New to lattices or category equations?** Start with the [doctested introduction to lattices and lattice equation systems](doc/introduction.md), covering the definitions, canonical filtrations, equation operators and worked examples.

## Research papers

The [research neighbors](neighbors.md#ai-assisted-lattice-research-with-lean-proofs) page surveys recent AI-assisted lattice research with Lean proofs.
The [coverage map](doc/lean-lattice-coverage.md) compares ten works with the library's Lean proofs and Python examples and lists [research priorities](doc/lean-lattice-coverage.md#what-to-process-next).

| Paper | certXiv | Zenodo DOIs | Companion code |
| --- | --- | --- | --- |
| [Canonical filtrations of dyadic sieve probability roots](paper/root-tower/README.md) | [2612.00136v2](https://certxiv.org/abs/certxiv:2612.00136v2) | v2 [10.5281/zenodo.25516844](https://doi.org/10.5281/zenodo.25516844) | [Lean and Python](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f) |
| [Moving sieve boundaries and the mean square of the Riemann zeta function](paper/sieve-mean-square/README.md) | [2612.00135v3](https://certxiv.org/abs/certxiv:2612.00135v3) | v3 [10.5281/zenodo.25516861](https://doi.org/10.5281/zenodo.25516861) | [Lean and Python](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89) |
| [Quantum Error Correction on Least-Prime-Factor Supports](paper/quantum-sieve/README.md) | [2612.00131v3](https://certxiv.org/abs/certxiv:2612.00131v3) | v3 [10.5281/zenodo.25516976](https://doi.org/10.5281/zenodo.25516976)<br>v1 [10.5281/zenodo.25420109](https://doi.org/10.5281/zenodo.25420109) | [Lean and Python](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911) |
| [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements](paper/README.md#reconstructing-ordered-prime-sieves-from-stationary-random-walk-agreements) | [2612.00128v3](https://certxiv.org/abs/certxiv:2612.00128v3) | v1 [10.5281/zenodo.25419852](https://doi.org/10.5281/zenodo.25419852) | [v4 draft](paper/sieve-family-v4/README.md) · [v3 Lean and Python](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d) |
| [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](paper/README.md#arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains) | [2612.00067v4](https://certxiv.org/abs/certxiv:2612.00067v4) · [TCB-0](https://certxiv.org/abs/certxiv:2612.00067v4#verification-record)<br>[Provisional AI review · 83/100](paper/arithmetic-control-v4/README.md#ai-review) · [2612.00067v3](https://certxiv.org/abs/certxiv:2612.00067v3) | v2 [10.5281/zenodo.25158318](https://doi.org/10.5281/zenodo.25158318)<br>v1 [10.5281/zenodo.25157487](https://doi.org/10.5281/zenodo.25157487) | [v4 manuscript](paper/arithmetic-control-v4/arithmetic-flag-control-v4.pdf) · [Lean and Python](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) |
| [Online lattice geometry of words: Level-two Simon congruence, roots and exact invariants](paper/README.md#online-lattice-geometry-of-words) | [2612.00054v2](https://certxiv.org/abs/certxiv:2612.00054v2) | v3 [10.5281/zenodo.24988676](https://doi.org/10.5281/zenodo.24988676)<br>v2 [10.5281/zenodo.24966040](https://doi.org/10.5281/zenodo.24966040)<br>v1 [10.5281/zenodo.24938394](https://doi.org/10.5281/zenodo.24938394) | [Python](https://github.com/kummahiih/online-word-lattice-verification) |

Zenodo DOIs are listed newest first. The [archive index](paper/README.md#zenodo-archives) explains where Zenodo and certXiv version numbers differ.

[**CCIV — Category equations and their roots**](doc/category-equation-roots.md) applies the root equations from the API examples to all six papers. [Read the collection draft](paper/category-equations/category-equations.pdf).

[**CCVI — Finite-list recovery from a tied sieve root**](doc/tied-roots.md) connects [the component algorithm](doc/component-roots.md) to cutoff recovery and error correction. [Read the paper](paper/tied-roots/tied-roots.pdf) or [try the standalone decoders](paper/tied-roots/README.md).

The [paper index](paper/README.md) collects PDFs, worked chapters, earlier editions and verification instructions.
It also covers the manuscripts on [ordered sieve pruning](paper/sieve-family/README.md) and [stationary coincidences](paper/divisibility-walk/README.md).

## Install and run

Python 3.10+ and Git are required. Installation uses a pinned commit of `python-category-equations`, SymPy 1.14.0 and `mpmath>=1.3.0` within SymPy’s supported range. On Linux or macOS, run these commands from the repository root.

```sh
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

Here the $`e_i`$ are coefficient vectors in the supplied basis, rather than ambient Euclidean unit vectors. The successive quotient covolumes are 1, 2 and 4. Squared cumulative covolumes are 1, 1, 4 and 64.

## Equations

The library builds genuine terms using `from_operator`:

```python
from lattice_filtration_equations import canonical_filtration, filtration_equations

stages = canonical_filtration([[1, 0, 0], [0, 4, 0], [0, 0, 16]])
e = filtration_equations(stages)
print(e.chain)
print(e.adjacent)
print(e.transitive)
assert e.chain_edges == e.adjacent_edges
```

In the notation of the underlying library, these three terms are:

```text
chain      = C(L0) * C(L1) * C(L2) * C(L3)
adjacent   = C(L0)*C(L1) + C(L1)*C(L2) + C(L2)*C(L3)
transitive = C(L0)*C(L1,L2,L3) + C(L1)*C(L2,L3) + C(L2)*C(L3)
```

The transitive term is constructed in expanded pairwise form in the code. The grouped expression above has the same edges and exposed interfaces as the expanded term. For these ordinary terms, `+` unions connections and exposed interfaces; `*` creates directed connections. `evaluate()` calls the real connector callback to collect inclusion edges. For stages L0 through Lk (k >= 1), the actual upstream boundary properties are:

| Term | `.sinks` (left interface) | `.sources` (right interface) | Directed edges |
| --- | --- | --- | --- |
| `chain` | L0 | Lk | L_i -> L_(i+1) |
| `adjacent` | L0, ..., L_(k-1) | L1, ..., Lk | L_i -> L_(i+1) |
| `transitive` | L0, ..., L_(k-1) | L1, ..., Lk | L_i -> L_j for i < j |

The upstream library names its exposed properties `.sinks` and `.sources` as shown; do not confuse them with the origin and destination of a directed edge passed to the connector. For k > 1, chain and adjacent have identical evaluated edge sets but different exposed interfaces, so they are not contextually equal. For k = 1, all three terms are contextually equal. Matching edge sets alone is not a valid rewrite criterion. `transitive` explicitly constructs all strict inclusion edges; it does not pretend the library automatically computes graph closure. Node labels map to `Stage` objects containing the actual integer coefficient bases, squared covolumes and quotient ranks.

## Research and worked examples for human reasoning

Browse the topic indexes below for numbered chapters, executable examples and mathematical derivations. Chapter numbering is preserved.

### Library mind map

The map groups the implemented examples by mathematical subject. The
research roadmap is shown separately from implemented results.

```mermaid
mindmap
  root((Lattice research library))
    Filtrations and structure
      Canonical slopes and degrees
      Duality and subquotients
      Parametric families and symmetry
      Flags and tensor powers
    Symbolic category equations
      Typed lattice maps
      Ordered-kernel transformation certificates
      Compositional guarded transformations
      Guarded tensor and exterior transport
      Weighted-flag-guided transformations
      Orthogonal component and triangular certificates
      Quantitative slope and covolume admissibility
      Arithmetic compatibility inside ordered guards
      Concentration-guided canonical guard selection
      Nonnested slope-block guard selection
      Saturated integral agreement kernels
      Intrinsic canonical flags of agreement domains
      Exact short-span stages of agreement domains
      Arithmetic compatibility of agreement domains
      Inverse arithmetic control of planar canonical directions
      Minimum-index control of complete canonical flags
      Minimum-index control of partial canonical flags
      Global optimization of mixed canonical flags
      Exact higher-rank stability certificates
      General canonical-flag optimization
      Incidence deduction
      Word positions and probability root filtrations
      Categorical equation solving
      Subtraction and exact roots for selections
      Tensor stages and simultaneous arrivals
      Testing tensor filtrations on subgrids
      Balanced comparisons as category equations
      Sieve probability roots on independent and shared events
      Recovering counts from marked probability roots
      Rounded counts as roots of category equations
      Factored and lazy metrics
      Certified rewrites
    Euclidean lattice arithmetic
      Exact bases and Gram matrices
      Exterior and reciprocal lattices
      Shortest vectors and closest points
      Symbolic search and benchmarks
        Exact goal-directed routing
        Canonical-stage A*
        Shortest-vector comparisons
    Module and Gaussian lattices
      Trace metrics and real places
      Module structures and projections
      Gaussian mass and duality
      ML-KEM mathematical foundations
    Arithmetic compatibility
      Rational heights and product formula
      Shared path bounds and nonzero minors
      Signed heights and auxiliary columns
      Volumes and traces along paths
      Joint projectors and cube lattices
      Finite glue transport and inherited degree changes
      Integral harmonic extensions
      Two-port laws and determinant minima
      Boundary data and shifted theta series
      Walk probabilities and port lattices
      Signed shell measurements, record lattices and correction
      Prime sieve supports and quantum error correction
      Local denominators and indices
      Twists and common kernels
      Coincidence lattices and moire
      GRH-inspired elementary examples
    Crystals and projections
      Rotations and scaling
      Periodic levels and motifs
      Cut-and-project quasicrystals
      Parent arithmetic filtrations
      Musical applications
    Verification
      Exact certificates
      Executable examples and tests
      Lean mathematical models
    High-dimensional lattice cells
      Fundamental-cell concentration
      Squared-distance moments and bounds
      Discrete lattice shell counts
      Packing and covering
      Contact graphs and canonical filtrations
      Quantization and normalized moments
      Canonical slope-stage concentration
        Effective concentration rank
    Planned lattice research
      Primary filtration-certified transformations
        Further filtration-guided transformations
      Secondary concentration research
        Discrete Gaussian concentration
        Arithmetic compatibility concentration
        Projected acceptance windows
        Nonorthogonal Voronoi quantization
        High-dimensional covering efficiency
        General lattice concentration inequalities
```

### Library application examples

- [High-dimensional lattice cells and concentration](doc/examples/lattice-concentration.md) — CXXIII–CXXVIII, CLIII–CLIV
- [Contact graphs and canonical filtrations](doc/examples/lattice-concentration.md#contact-graphs-and-canonical-filtrations) — CLXXXVII

- [Canonical filtrations and exact lattice maps](doc/examples/filtrations-and-maps.md) — I–VIII, CIX–CXIX, CXXI, CXXIX–CXXXV, CXXXVII–CXXXIX, CXLII–CLI
- [Parametric families and symmetry](doc/examples/parametric-families.md) — IX–XII
- [Incidence relations and equation deduction](doc/examples/incidence-deduction.md) — XIII–XXI
- [Categorical foundations and equation solving](doc/examples/categorical-foundations.md) — XXII–XXIX, CLV–CLXXIII, CXCVIII–CCXVI
  - [CCX — Which tensor stages do the factor filters predict?](doc/tensor-filters.md) Try two diagonal factors and test all 197 candidate flags on a three-by-three grid.
  - [CCXI — Are 3×3 checks enough for a tensor filtration?](doc/tensor-subgrids.md) Try a 4×4 table that becomes possible after deleting any row or column.
  - [CCXII — Which tensor filtrations are possible on a finite grid?](doc/tensor-cancellation.md) Prove a necessary and sufficient rule by induction, then apply it to three factors and to a 4×5 grid.
  - [CCXIII — What do tensors reveal about sieve probability roots?](doc/sieve-tensors.md) Read several bits from one flag and compare jump lattices on independent and shared events.
  - [CCXIV — How do equal slopes merge in a tensor filtration?](doc/tensor-grades.md) Count seven directions in one jump and test a nonorthogonal flag.
  - [CCXV — What does a sum of full sections miss?](doc/full-sections.md) Count the missing cosets and see why saturation can reverse a filtration.
  - [CCXVI — Which block isometries survive enlargement?](doc/glue-extension.md) Compare embedded glue, surviving symmetries and canonical stages.
- [Boundary values and integer lattices](doc/examples/categorical-foundations.md#boundary-values-and-integer-lattices) — CLXXIV–CLXXVI
- [Signed Fourier samples and record lattices](doc/examples/categorical-foundations.md#signed-fourier-samples-and-record-lattices) — CLXXVII–CLXXXIII
- [Random walks and port lattices](doc/examples/categorical-foundations.md#random-walks-and-port-lattices) — CLXXXIV–CLXXXVI, CXCII
- [Moving sieve boundaries and probability roots](doc/examples/categorical-foundations.md#from-moving-sieve-boundaries-to-the-critical-line) — CXCIII–CXCVI
- [Quantum error correction on sieve supports](doc/examples/categorical-foundations.md#quantum-error-correction) — CLXXXVIII–CXCI, [CCIX](doc/quantum-supports.md)
- [Factored metrics and symbolic lattice geometry](doc/examples/symbolic-lattice-geometry.md) — LXXVIII–LXXXII, CVIII, CXXXVI, CXL, CXLI and CXCVII
- [Geometric operations, crystals and quasicrystals](doc/examples/crystals-and-quasicrystals.md) — LXXXIII–LXXXVII, CXX, CXXII
  - [CXX — Illustrated quasicrystal moiré using the geometric API](doc/quasicrystal-moire.md)
  - [CXXII — Illustrated arithmetic filtrations of quasicrystal parents](doc/quasicrystal-arithmetic.md)

#### Riemann hypothesis (RH/GRH) research examples

Easy-first, exact rational lattice examples inspired by the
[Alpöge/Claude GRH formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
These are independent elementary reconstructions of selected arithmetic
and geometric ingredients, not a reconstruction or verification of RH/GRH.

- [CX — Rational product formula](doc/rational-product-formula.md)
- [CXI — Arithmetic height](doc/rational-height.md)
- [CXII — Rational height from a common sublattice](doc/relative-lattice-height.md)
- [CXIII — Local denominator clearing](doc/denominator-clearing.md)
- [CXIV — Gram bounds and rational corrections](doc/gram-bounds.md)
- [CXV — Finite rational twisted lattices](doc/rational-twists.md)
- [CXVI — Index–covolume inequality](doc/index-covolume.md)
- [CXVII — Rational rotations and coincidence lattices](doc/arithmetic-rotation.md)
- [CXVIII — Rational shears and common congruence kernels](doc/arithmetic-deformation.md)
- [CXIX — Illustrated moiré patterns and coincidence lattices](doc/moire-lattices.md)
- [CXXI — Filtration by arithmetic compatibility](doc/arithmetic-filtration.md)
- [CLXVII — Step bounds and nonzero minors](doc/chain-minors.md)
- [CLXVIII — Signed heights and auxiliary columns](doc/auxiliary-heights.md)
- [CLXIX — Volume on successive images](doc/chain-volumes.md)
- [CLXX — Traces and determinant transfer](doc/determinant-transfer.md)
- [CLXXI — Joint projectors on integer inputs](doc/joint-projectors.md)
- [CLXXII — Partial averages on the Boolean cube](doc/cube-filtration.md)
- [CLXXIII — What does the detector keep?](doc/reference-phase.md)

See the [GRH salvage roadmap](doc/grh-geometry-salvage-2026-12-06.md)
and [research neighbors](neighbors.md) for the source declarations,
assumptions and remaining research steps.

#### Symbolic shortest search and benchmarks

##### Symbolic shortest-path search

[**CVIII — Illustrated shortest-path tutorial**](doc/symbolic-shortest-path.md) — a runnable category-equation search that minimizes geometric distance, with lattice pictures, Mermaid diagrams and unit-tested optimality certificates.

```sh
python3 -m lattice_filtration_equations.symbolic_shortest_path
```

##### Symbolic shortest-vector search

[**Illustrated shortest-vector tutorial (paper-aligned)**](doc/symbolic-shortest-vector.md) — signed category-equation proposals, geometric cancellation and globally verified Euclidean minima, with pictures and Mermaid diagrams.

```sh
python3 -m lattice_filtration_equations.symbolic_shortest_vector
```

##### Benchmarks and lightweight certificates

[**Benchmark subpage**](doc/benchmarks.md) — matched shortest-path and shortest-vector comparisons, commands, exact certificates, timing, memory and work-count protocols.

#### Music and composition

- [Geometric music and composition](doc/examples/music.md) — LXXXVIII, supplement and CLII (MIDI, WAV, fractal lyrics and quasicrystal music)

### ML-KEM paper examples

- [Exact basis construction and orthogonal geometry](doc/examples/basis-geometry.md) — LXXXIX–CVII

- [Canonical slopes, degrees and duality](doc/examples/slopes-and-duality.md) — XXX–XLVI
- [Gaussian mass and lattice estimates](doc/examples/gaussian-estimates.md) — XLVII–L
- [Module lattices and exact metric identities](doc/examples/module-lattices.md) — LI–LXIII
- [Flags, Weyl components and tensor powers](doc/examples/flags-and-tensor-powers.md) — LXIV–LXXVII

These study the mathematical foundations of the lattice paper relevant to ML-KEM; they do not implement ML-KEM or a cryptographic attack.

## Mathematics and exactness

For a Euclidean lattice L, define the slope of a nonzero lattice M as $\log(\det M)/\mathrm{rank}(M)$, where det means covolume. We use the convention with increasing slopes (equivalently, decreasing slopes if one uses negative log covolume). The canonical filtration is the increasing chain of saturated sublattices with semistable orthogonal-projection quotients and strictly increasing successive slopes. Semistability means every nonzero sublattice has slope at least that of the whole lattice. Rank zero has covolume 1 by convention, as used for the initial stage L0 of a positive-rank filtration; the original solver does not accept a standalone rank-zero Gram matrix.

The original `canonical_filtration` function accepts a nonempty square symmetric Gram matrix with Python `int` entries (not booleans, floats or `Fraction` instances). The supported matrices must be positive definite. Empty input and invalid entries raise `ValueError`; unsupported nonorthogonal shapes above rank two raise `NotImplementedError` after the initial input checks. It implements two exact cases:

1. **Orthogonal basis, arbitrary positive rank, positive integer diagonal.** Sort the squared lengths and group ties. For any rank-r sublattice with integer coefficient basis, Cauchy–Binet expresses its squared covolume as a sum of products of r squared axis lengths times squared integer minors. At least one minor is nonzero, so the covolume is no smaller than that of the r shortest axes. At a strict gap, their span is the unique minimizing rank-r subspace; equal-length axes form a single semistable block. This gives exactly the canonical filtration.
2. **Arbitrary rank-two positive definite integer Gram matrix.** Gauss reduction finds a primitive shortest vector u with squared norm a. Let D be the Gram determinant. The line Zu is destabilizing exactly when $a^2\lt D$. If it is, the projected quotient has squared covolume $D/a$, which is strictly greater than a. Otherwise the full lattice is semistable, including equality, and no intermediate step is added. In the destabilizing case the line is unique: two independent vectors with squared lengths a would generate a sublattice of squared covolume at most $a^2\lt D$, impossible. The returned rank-two basis is unimodular in the original coordinates.

All determinant and threshold computations use Python integers and fractions, not floating-point logarithms. A rank-r quotient's squared covolume is stored as a rational number; its slope is $\log(d)/(2r)$, where $d$ is its squared covolume. The graph uses the actual filtration stages as nodes. The library is not a general numerical lattice solver: the filtration arithmetic determines canonical stages, then the graph equations encode them. The separate [lazy incidence constructor](doc/lazy-lattice.md) takes a category equation as input and evaluates its metric directly.

The separate `canonical_small_filtration` and `canonical_period_filtration` APIs also solve general positive definite rational Gram matrices up to rank three (subject to a certified enumeration budget); see [canonical crystal filtrations](doc/crystal-filtration.md). General nonorthogonal canonical flag discovery in rank four or higher is not supported by these solvers, although special families admit exact symmetry certificates and supplied flags can be checked. Positive integer diagonal Gram matrices are supported at any positive rank by the original solver. This is not a general Harder–Narasimhan algorithm, a speedup claim, or a recreation of the paper's quantum sampler. The orthogonal method takes $O(n^2)$ input inspection and $O(n\log n)$ sorting; the graph closure uses $O(k^2)$ explicit edges for k stages. Graph term construction may cost more due to upstream implementation details.

## Tests and verification

- Exact arithmetic tests cover equal slopes, noncoordinate shortest vectors, stable lattices, invalid input and a brute-force rank-two cross-check.
- Graph integration tests check evaluated edges, exposed interfaces, contextual inequality of multi-step chain and adjacent terms, and equality of grouped and expanded transitive terms. A single-step filtration is also checked.
- GitHub Actions checks Python 3.10 and 3.12, dependencies and the Lean build. See [verification coverage](doc/quality-control.md#verification-coverage) for the example commands, chapter doctests and separate kernel checks, and [CI runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions) for results.

## Dependency security

See the [dependency vulnerability assessment](doc/vulnerability-assessment.md)
for the reviewed dependency inventory, known advisories, CI hash checks and
residual risks. [AGENTS.md](AGENTS.md) links the research and security guidance
for contributors and coding agents.

## Research directions

The [coverage map](doc/lean-lattice-coverage.md#what-to-process-next) proposes this order for work on the AI-assisted lattice papers.

1. **[Tensor filtrations](doc/tensor-grades.md)** — CCXIV merges equal slopes for supplied grades, counts ranks and checks a nonorthogonal example.
2. **[Full sections and index](doc/full-sections.md)** — CCXV proves the squared-index correction and gives a sharp bound for two near-optimal sections.
3. **[Extending block isometries](doc/glue-extension.md)** — CCXVI proves the finite quotient criterion, separates inclusion from equality and tests primary obstructions.
4. **[Local degrees](doc/continuation-prompt.md#finite-glue-extension--24-december-2026)** — Next, compare degree shifts with direct index calculations at one prime in an adapted basis.
5. **[Covering and quantization](doc/quantization.md)** — Verify the 24 contacts, then compute the covering radius and normalized second moment of a nonorthogonal planar cell.

[Questions to try](research/questions.md) · [Observations](research/observations.md) · [Connections](research/connections.md) · [Failed ideas](research/failures.md)

[Can counts be roots of a category equation?](doc/count-equations.md)
Start with [two rounded readings](doc/rounded-roots.md). Find the
possible counts and see when the two-root equation works.

[Can we recover the counts without the denominator?](doc/population-counts.md)
Find every population consistent with the probability roots and see
when one lattice measurement determines the original counts.

[A filtration as the solutions of one equation](doc/filtration-words.md)
Change the last letter of a word to create a stage. Build a probability
experiment from the solutions and recover the same marked filtration.

[Directed arrows from a lattice filtration](doc/filter-arrows.md)
See which axes have to enter together and when the arrows recover
a probability comparison.

[Roots of a category equation](doc/discard-roots.md) Start with `(X-A)*(X-B)`.
Find the exceptions, prescribe the roots and recover the gaps in a word.

[Can two observers see a third letter?](doc/word-origins.md) Start with
two words that agree on every pair count. Follow the probability roots
through a lattice filtration to the category equations it generates.

[Theta research checkpoint](doc/theta-continuation-prompt.md) · [Roadmap](doc/theta-research-roadmap.md) · [Sources](doc/theta-source-index.md) · [Theta fibers](doc/theta-fibers.md) · [Kernel and Fourier examples](doc/examples/categorical-foundations.md#kernel-and-fourier-examples)

The [chain bound](doc/chain-gauge.md) depends on the [shared middle lattice](doc/path-lattices.md).
For a prescribed canonical line, compare the minimum index at
[one prime](doc/one-prime-flags.md), [several primes](doc/simultaneous-flags.md)
and [all primes](doc/all-prime-flags.md).

[Continuation prompt](doc/continuation-prompt.md): active easy-first research plan for high-dimensional lattice cells, shell counts, covering and quantization.

[Four-paper geometry salvage — 2026-12-05](doc/four-paper-geometry-salvage-2026-12-05.md): dated selective research TODO list.

[GRH arithmetic geometry salvage — 2026-12-06](doc/grh-geometry-salvage-2026-12-06.md): easy-first plan for exact rational heights, indices, Gram bounds and finite twists.

[Research neighbors](neighbors.md): collected references on lattice filtration,
graph expressions and related methods.

[Source proof index](doc/source-proof-index.md): mathematical coverage and proof status.

See [the research design and executable examples](doc/structure-aware-symbolic-solver.md).
Version 0.2.0 adds graph-to-lattice embedding, exact rank-two filtration-guided
factorization candidates, and a direct neighborhood-intersection control.
Accepted candidates are checked against the original graph equation's contextual semantics, including exposed interfaces, frozen operations, connector identity and special I/O dispatch. Boundary repair is followed by `context_equal`; edge agreement alone is insufficient. Version 0.4.0 extends the bounded, proof-checked e-graph to the original C,
I, O, +, *, and - operators, with contextual equality, boundary-preserving
lattice proposals, congruence rebuilding, additive cost extraction, and
plain/intersection/lattice modes. See [equality saturation](doc/equality-saturation.md)
for worked examples, invariants, and limits. Higher-order lattice search,
complete e-matching and performance comparisons remain future work.
This prototype does not claim a speedup.

## Lean formalization

See [lean/README.md](lean/README.md) for the upstream Set/product identity,
the graph-algebra model (including I/O dispatch and boundary repair), and
exact rank-two lattice arithmetic. Run `lake build` from the root.
The Lean proofs also connect a computed rank-two lattice certificate to a
contextually equivalent category expression with delta-boundary repair;
see [certified transformation](doc/certified-transformation.md). They are
mathematical models and do not certify the full Python implementation.
[Guarded transformation calculus](lean/GuardedTransformation.lean) proves
conditional equality, kernel coverage under explicit hypotheses and
finite typed composition with pulled-back guards (CXXIX–CXXX).
[Guarded transport](lean/GuardedTransport.lean) covers generator and
finite-combination congruence and the all-later kernel criterion (CXXXI),
with matrix functoriality kept as an explicit premise.
[Orthogonal component calculus](lean/OrthogonalComponents.lean) proves
normalized section/projector identities and ordered correction and
energy-ledger implications (CXXXIII), under supplied metric identities.
[Arithmetic and slope ledgers](lean/ArithmeticGuards.lean) give the
cleared norm-volume filter and compatibility restriction implications
(CXXXIV–CXXXV), with explicit geometric and quotient premises.
[Certified shortest paths](lean/CertifiedShortestPath.lean) formalizes
finite-walk optimality from heuristic and settled-cut premises, not the
Python queue or radical comparator (CVIII, CXXXVI).
[Weighted flag certificates](lean/WeightedFlagCertificate.lean) prove
finite fixed-basis supporting inequalities and coordinate uniqueness
in an integer-cleared model (LXXV, CXXXII).
[Finite concentration ledgers](lean/LatticeConcentration.lean) cover
central fractions, effective-rank bounds and grouped moment identities
in cleared units, not continuous integration (CXXIII–CXXVIII).

## References

- [Anthropic, Galactic quasi-polynomial quantum algorithms for integral and module lattices (2026), formalization and paper collection](https://github.com/anthropics/formal-math/tree/main/lattices).
- [Subspace Flatness Conjecture, canonical filtration discussion](https://epubs.siam.org/doi/full/10.1137/25M1795546).
- [python-category-equations upstream documentation](https://github.com/kummahiih/python-category-equations/blob/master/README.md).

This project is released under the [MIT License](LICENSE). Third-party material retains its original license and copyright notices; see [lean/UPSTREAM-LICENSE](lean/UPSTREAM-LICENSE) for the upstream Lean material. Dependencies retain their respective licenses.

**Python example sources:** [`__main__.py`](src/lattice_filtration_equations/__main__.py) · [`symbolic_shortest_path.py`](src/lattice_filtration_equations/symbolic_shortest_path.py) · [`symbolic_shortest_vector.py`](src/lattice_filtration_equations/symbolic_shortest_vector.py)

## Quality control

- [Quality-control review](doc/quality-control.md) — original findings, fixes and verification evidence.
- [Second quality-control review](doc/quality-control-followup.md) — follow-up findings, priorities and paper-impact assessment.
- [Dependency vulnerability assessment](doc/vulnerability-assessment.md) — dependency risks and CI audit controls.
