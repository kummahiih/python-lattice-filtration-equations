# Canonical lattice filtration equations

Which lattice directions belong together? This Python library computes a **canonical filtration**, a nested sequence of sublattices, from a **Gram matrix** of basis inner products. It uses exact arithmetic and writes the inclusions between stages as **category equations**.

> **Terminology.** A *canonical lattice filtration* is the chain of saturated sublattices $`0=L_0\subsetneq L_1\subsetneq\cdots\subsetneq L_k=L`$ computed from one lattice’s Gram matrix. Its successive quotients are semistable with strictly increasing slopes. The category equation terms `chain` and `adjacent` encode consecutive inclusions. `transitive` encodes all strict inclusions between stages.
>
> Combining two lattices requires a separate operation such as `tensor_product(A, B)`. In digital signal processing (DSP), a *canonical lattice filter* uses forward and backward recursions with reflection coefficients $`k_m`$ and unit delays $z^{-1}$. In order theory, a *lattice filter* is a nonempty upward-closed, meet-closed subset of a lattice.

<a name="research-papers"></a>

[Introduction](doc/introduction.md) · [**Research papers**](paper/README.md) · [API examples](#api-examples) · [Research directions](#research-directions) · [Worked chapters](#research-and-worked-examples-for-human-reasoning) · [Contributor guide](AGENTS.md)

## Install and run

With Git and Python 3.10+ installed, [activate a virtual environment](doc/api-examples.md#install-and-run) and run these commands from the repository root.

```bash
python -m pip install .
python -m lattice_filtration_equations
```

## API examples

**When do two directions enter together?** The three perpendicular basis vectors below have lengths 1, 2 and 2. The tied pair enters in one step, so the rank jumps from 1 to 3.

```pycon
>>> from lattice_filtration_equations import canonical_filtration, filtration_equations
>>> stages = canonical_filtration([[1, 0, 0], [0, 4, 0], [0, 0, 4]])
>>> [stage.rank for stage in stages]
[0, 1, 3]
>>> print(filtration_equations(stages).chain)
C(L0) * C(L1) * C(L2)

```

<a name="equations"></a>

`L2` is the stage of rank 3. The labels count stages, and `*` connects successive stages. [Compare three equations](doc/api-examples.md#equations) to see why identical edges can expose different inputs and outputs.

**What if the basis is skew?** The difference of the two basis vectors has squared length 1 and generates the first nonzero stage.

```pycon
>>> line = canonical_filtration([[5, 6], [6, 8]])[1]
>>> print(line.basis, line.det_squared)
((1, -1),) 1

```

### Mathematics and exactness

`canonical_filtration` accepts positive definite integer Gram matrices. It handles diagonal matrices in any positive rank and all rank-two cases. The [small-rank solvers](doc/crystal-filtration.md) handle rational inputs through rank three within an enumeration budget. See the [API guide](doc/api-examples.md#mathematics-and-exactness) for slope conventions and limits.

## Research directions

[CCXIV](doc/tensor-grades.md) groups equal slopes in tensor filtrations. [CCXV](doc/full-sections.md) shows how the index of a sum in its saturation changes squared covolume. [CCXVI](doc/glue-extension.md) characterizes which block isometries extend using the embedded glue subgroup. [CCXVII](doc/local-degrees.md) compares signed local lengths and inherited projected volumes, including flags that cease to be canonical. [Section 9](doc/shifted-sections.md) tests when two lattices admit a common adapted basis.

[CCXVIII — Planar Voronoi cells](doc/planar-voronoi.md) compares a rectangle and a hexagon with identical inherited quotient metrics. Their worst and mean squared errors recover different lattice shapes.

[CCXIX — A plane followed by a line](doc/planar-attachment.md) shows why the shift minimizing the mean error can preserve the worst error. The [next geometry question](doc/continuation-prompt.md#extremal-attachments) asks when one shift minimizes both.

[CCXX — How much dimension can overlap hide?](doc/orbit-overlap.md) uses six sites from a quantum code to explain steps in two recent RH arguments. Two larger examples have the same period overlaps and category chain, yet their lattice ranks are 55 and 66.

**[What can overlapping observations tell us together?](doc/overlap-information.md)** Use category equations to find the missing measurement, recover the rank in the sieve example and simplify two steps in the shortened Alpöge–Claude argument.

[CCXXI — How many sieve rows recover the cutoff?](doc/cutoff-recovery.md) Any pair of the four rows works through 4095. Rows 3 and 9 fail later. A [second row chosen from the first answer](doc/cutoff-recovery.md#a-second-row-that-always-works) always works from cutoff 9.

[CCXXII — How rare are ambiguous sieve readings?](doc/short-separators.md) A short row separates an entire interval. Test [finite menus](doc/observation-decisions.md) and see why [integer sums of pair readings](doc/record-torsion.md) can miss a target that the pairs determine.

[CCXXIII — Which rows can still agree?](doc/primitive-slopes.md) One gcd identifies every live row that fails on a pair. Use the resulting blocks to price a decision tree or [bound large candidate lists](doc/large-fibers.md).

[CCXXIV — What does one more direction cost?](doc/shared-obstructions.md) Compare two families of equal rank, then select short forms while certifying their joint arithmetic index.

[CCXXV — What can the selected forms pay for?](doc/gram-floor.md) [Cancel the main height at the selected rank](paper/selected-rank/README.md) and test when [two translates](doc/frame-separation.md) can share a denominator.

Use the [coverage map](doc/lean-lattice-coverage.md) for local results, [research neighbors](neighbors.md#ai-assisted-lattice-research-with-lean-proofs) for original sources and the [continuation prompt](doc/continuation-prompt.md) for the next experiment.

**Parallel direction — [Sampled systems and digital filters](doc/examples/sampled-systems.md).** [DSP I](doc/sampled-filter.md) samples an RC circuit. [DSP II](doc/filter-equations.md) asks when exchanging two filter equations preserves the output but changes the canonical filtration. [DSP III](doc/stream-equations.md) reconstructs one equation from the integer records it accepts at every length. [DSP IV](doc/arithmetic-rewrites.md) tests whether equivalent implementations admit an integral rewrite route. [DSP V](doc/block-inverse.md) recovers multiple-input equations and shows when a state can travel by several routes together.

[Research guide](doc/research-guide.md) · [Questions](research/questions.md) · [Observations](research/observations.md) · [Connections](research/connections.md) · [Failed ideas](research/failures.md)

## Research and worked examples for human reasoning

<a name="library-mind-map"></a>

Start with [Chapter I](doc/worked-lattice-examples.md), [look up a chapter number](doc/research-guide.md#chapter-numbers) or browse the [mind map](doc/research-guide.md#library-mind-map). Each topic index pairs chapters with runnable Python modules.

### Library application examples

<a name="music-and-composition"></a>
<a name="riemann-hypothesis-rhgrh-research-examples"></a>

| Goal | Chapter indexes |
| --- | --- |
| Compute a filtration or compare maps | [Filtrations and exact maps](doc/examples/filtrations-and-maps.md) · [Families and symmetry](doc/examples/parametric-families.md) |
| Solve equations | [Incidence and deduction](doc/examples/incidence-deduction.md) · [Categorical foundations and applications](doc/examples/categorical-foundations.md) |
| Study distances and cells | [Symbolic geometry](doc/examples/symbolic-lattice-geometry.md) · [Concentration and covering](doc/examples/lattice-concentration.md) |
| Explore geometric models | [Crystals and quasicrystals](doc/examples/crystals-and-quasicrystals.md) · [Music and composition](doc/examples/music.md) |
| Connect arithmetic and geometry | [RH/GRH-inspired examples](doc/research-guide.md#riemann-hypothesis-rhgrh-research-examples) |
| Trace a sampled signal | [Sampling, filters and integral records](doc/examples/sampled-systems.md) |

<a name="symbolic-shortest-search-and-benchmarks"></a>
<a name="symbolic-shortest-path-search"></a>
<a name="symbolic-shortest-vector-search"></a>
<a name="benchmarks-and-lightweight-certificates"></a>

**Search tutorials** · [Shortest paths](doc/symbolic-shortest-path.md) · [Shortest vectors](doc/symbolic-shortest-vector.md) · [Benchmarks and certificates](doc/benchmarks.md)

### ML-KEM paper examples

These chapters study the mathematics of the [lattice paper](https://github.com/anthropics/formal-math/tree/main/lattices). The library implements neither ML-KEM nor a cryptographic attack.

[Slopes and duality](doc/examples/slopes-and-duality.md) · [Gaussian estimates](doc/examples/gaussian-estimates.md) · [Module lattices](doc/examples/module-lattices.md) · [Flags and tensor powers](doc/examples/flags-and-tensor-powers.md) · [Basis geometry](doc/examples/basis-geometry.md)

## Tests and verification

<a name="lean-formalization"></a>

[Lean proofs](lean/README.md) establish mathematical statements under explicit assumptions. [Python tests](doc/quality-control.md#verification-coverage) check the implementation separately. Matching graph edges alone establishes neither equality of typed maps nor a geometric isometry.

<a name="quality-control"></a>
<a name="dependency-security"></a>

[CI runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions) · [Quality review](doc/quality-control.md) · [Follow-up](doc/quality-control-followup.md) · [Dependency security](doc/vulnerability-assessment.md)

## References

[Research neighbors](neighbors.md) · [Subspace Flatness Conjecture](https://epubs.siam.org/doi/full/10.1137/25M1795546) · [python-category-equations](https://github.com/kummahiih/python-category-equations) · [Upstream API](https://github.com/kummahiih/python-category-equations/blob/master/README.md)

[MIT License](LICENSE) · [Upstream Lean license](lean/UPSTREAM-LICENSE). Third-party materials retain their own licenses.
