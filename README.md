# Canonical lattice filtration equations

Which lattice directions belong together? This Python library computes a **canonical filtration**, a nested sequence of sublattices, from a **Gram matrix** of basis inner products. It uses exact arithmetic and writes the inclusions between stages as **category equations**.

> **Terminology.** A *canonical lattice filtration* is the chain of saturated sublattices $`0=L_0\subsetneq L_1\subsetneq\cdots\subsetneq L_k=L`$ computed from one lattice’s Gram matrix. Its successive quotients are semistable with strictly increasing slopes. The category equation terms `chain` and `adjacent` encode consecutive inclusions. `transitive` encodes all strict inclusions between stages.
>
> Combining two lattices requires a separate operation such as `tensor_product(A, B)`. In digital signal processing (DSP), a *canonical lattice filter* uses forward and backward recursions with reflection coefficients $`k_m`$ and unit delays $z^{-1}$. In order theory, a *lattice filter* is a nonempty upward-closed, meet-closed subset of a lattice.

<a name="research-papers"></a>

[**Documentation index**](INDEX.md) · [API examples](INDEX.md#api-examples) · [Research chapters](INDEX.md#research-chapters) · [All Markdown files](INDEX.md#all-markdown-files)

[Introduction](doc/introduction.md) · [Research papers](paper/README.md) · [Research directions](doc/research-directions.md) · [Contributor guide](AGENTS.md)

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

[Try a skew basis](doc/api-examples.md#a-skew-basis) where the shortest direction is the difference of two basis vectors. The [API examples](INDEX.md#api-examples) link each calculation to the chapter that explains it.

### Mathematics and exactness

`canonical_filtration` accepts positive definite integer Gram matrices. It handles diagonal matrices in any positive rank and all rank-two cases. The [small-rank solvers](doc/crystal-filtration.md) handle rational inputs through rank three within an enumeration budget. See the [API guide](doc/api-examples.md#mathematics-and-exactness) for slope conventions and limits.

## Research directions

**Overarching research question** · [Which observations determine a canonical filtration?](doc/structural-recovery.md)

When we can measure only some sections of a lattice or some windows of a sequence, which stages can we recover? How much error can those conclusions tolerate?

**[CCXXVIII — Canonical lattice filtrations and neural network compression](doc/neural-compression.md)**

[Test the pruning algorithm](doc/neural-compression.md#test-the-pruning-algorithm) against individual scores and optimal subsets. It uses the lattice to propose groups and guards against higher refitted loss at every budget. [Published paper](https://certxiv.org/abs/certxiv:2701.00007v1) · [Lean proof scope](lean/README.md#neural-compression)

**[From excess entropy to finite price certificates](doc/research-directions.md#from-excess-entropy-to-finite-price-certificates)**

The four papers trace what a partial view can reveal. [Chapter CCXXVI](doc/coordinate-excess-entropy.md) shows how much information survives across time. In [Chapter CCXXVII](doc/forced-stages.md), seven readings force a plane to occur in every compatible lattice, yet they leave an earlier line undecided.

The [final paper](https://certxiv.org/abs/certxiv:2612.00235v1) gives the shortest list of prices that can expose a forced stage across the whole family. [Papers and Lean proofs](doc/research-directions.md#papers-and-verification) · [Open questions](doc/research-directions.md#open-questions)

[CCXXX — Extremal geometry of arithmetic persistence](doc/extremal-persistence.md) · [Bound survival along a random chain](doc/extremal-persistence.md#10-exact-probability-certificates)

[CCXXIX — Arithmetic persistence of canonical lattice filtrations](doc/arithmetic-persistence.md) · [Test a modulus](doc/api-examples.md#arithmetic-persistence) · [OpenAI Math neighbors](doc/openai-math-neighbors.md)

[Follow the connections between chapters](doc/research-directions.md).
Why does the same parity test appear in a square lattice and a digital filter?
How do overlapping sieve rows lead to separate questions about rank and index?
The [original entries](doc/research-directions.md#the-readme-record) and
[history by date](doc/research-directions.md#history-by-date) trace how the questions changed.

## Research and worked examples for human reasoning

<a name="library-mind-map"></a>

Start with [Chapter I](doc/worked-lattice-examples.md), [browse the research chapters](INDEX.md#research-chapters) or [look up a chapter number](doc/research-guide.md#chapter-numbers). The [mind map](doc/research-guide.md#library-mind-map) shows how the library fits together.

### Library application examples

<a name="music-and-composition"></a>
<a name="riemann-hypothesis-rhgrh-research-examples"></a>

Follow [filtrations and exact maps](doc/examples/filtrations-and-maps.md) into [category equations](doc/examples/categorical-foundations.md). The [application index](INDEX.md#library-application-examples) connects the runnable examples across geometry, music, digital filters and arithmetic.

<a name="symbolic-shortest-search-and-benchmarks"></a>
<a name="symbolic-shortest-path-search"></a>
<a name="symbolic-shortest-vector-search"></a>
<a name="benchmarks-and-lightweight-certificates"></a>

**Search tutorials** · [Shortest paths](doc/symbolic-shortest-path.md) · [Shortest vectors](doc/symbolic-shortest-vector.md) · [Benchmarks and certificates](doc/benchmarks.md)

### ML-KEM paper examples

These chapters study the mathematics of the [lattice paper](https://github.com/anthropics/formal-math/tree/main/lattices). The library implements neither ML-KEM nor a cryptographic attack.

Start with [slopes and duality](doc/examples/slopes-and-duality.md) or [browse all five topic guides](INDEX.md#ml-kem-paper-examples).

## Tests and verification

<a name="lean-formalization"></a>

[Lean proofs](lean/README.md) establish mathematical statements under explicit assumptions. [Python tests](doc/quality-control.md#verification-coverage) check the implementation separately. Matching graph edges alone establishes neither equality of typed maps nor a geometric isometry.

<a name="quality-control"></a>
<a name="dependency-security"></a>

[CI runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions) · [Quality review](doc/quality-control.md) · [Lean coverage report](doc/lean-coverage.md) · [Follow-up](doc/quality-control-followup.md) · [Third review](doc/quality-control-third.md) · [Dependency security](doc/vulnerability-assessment.md)

## References

[Research neighbors](neighbors.md) · [Subspace Flatness Conjecture](https://epubs.siam.org/doi/full/10.1137/25M1795546) · [python-category-equations](https://github.com/kummahiih/python-category-equations) · [Upstream API](https://github.com/kummahiih/python-category-equations/blob/master/README.md)

[MIT License](LICENSE) · [Upstream Lean license](lean/UPSTREAM-LICENSE). Third-party materials retain their own licenses.
