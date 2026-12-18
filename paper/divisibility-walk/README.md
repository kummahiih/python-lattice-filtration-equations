# Finite-size bias in stationary coincidences on the divisibility graph

Pauli Rikula · Independent researcher · Draft for discussion · 17 December 2026

[PDF](divisibility-walk.pdf) · [LaTeX](divisibility-walk.tex) ·
[BibTeX](references.bib) · [Proof coverage](CLAIM_MAP.md) ·
[Preliminary counts](preliminary.md) ·
[Research neighbors](../../neighbors.md#stationary-coincidences-on-the-divisibility-graph)

## The question

Pick two independent walkers at equilibrium. Keep a snapshot only if
the walkers occupy the same number. On twelve labels the chance of
a multiple of three rises from 61/258 to 41/111 when the common label
is known to be even. In the limit both probabilities are 1/9.

The draft asks why the finite probabilities differ. For two walkers
the leading correction weights each label by its squared divisor count.
Theorem 1A bounds the discrepancy for **every set of labels**. At a
million labels the worst error of the two-component approximation is
65.70 parts per million, within the bound of 131 parts per million.
For three or more, the first correction remembers the cutoff modulo
every fixed label. The paper separates these questions from the known
divisibility graph, Euler product and zeta distribution.

## Follow-up study

[Minimizing the walk equation](../../doc/divisibility-minimum.md) extends
Section 7. A [separate Lean proof](../../lean/LatticeFiltration/DivisibilityMinimum.lean)
establishes the minimum of ten products for twelve labels in the positive
language. The [solver](../../src/lattice_filtration_equations/divisibility_minimum.py)
also optimizes the tree cost in a specified symmetric form. This follow-up
is separate from the manuscript and its two-module replay.

## Reading and replay

1. [Count ordered arcs by hand](preliminary.md) at twelve labels.
2. [Build the network in two ways](../../doc/divisibility-walk.md).
   The [example module](../../src/lattice_filtration_equations/divisibility_walk.py)
   creates actual category terms and calls the library's canonical filtration.
3. [Recompute the table](../../verify_divisibility_walk.py) with Python 3.12
   from the repository root. This check is offline and uses only the
   standard library. The six rows run through one million labels.

```bash
python -I -S -B verify_divisibility_walk.py
```

After installing the project as described in the [main README](../../README.md),
run the separate library tests and the Lean build.

```bash
python -m lattice_filtration_equations.divisibility_walk
python -m doctest doc/divisibility-walk.md
python -m unittest discover -s tests -p test_divisibility_walk.py
lake build
lake env leanchecker -v LatticeFiltration.DivisibilityFinite LatticeFiltration.DivisibilityWalk
```

The [finite proof](../../lean/LatticeFiltration/DivisibilityFinite.lean)
derives Theorem 1A from graph adjacency and proves the weighted count
by degree blocks. The [additional lemmas](../../lean/LatticeFiltration/DivisibilityWalk.lean)
include filter intersections, star orientations, the covariance identity
and cancellation of the normalizing term in a residue comparison.
The analytic limits, geometric interpretation and Python implementation
require separate review. No certXiv submission or tier is claimed.

To typeset the self-contained source, run `pdflatex divisibility-walk.tex`
twice in this directory. The bibliography is included in the source.
The matching BibTeX file is for reference checking.

This study stands independently of [the introductory chapter proposal](https://github.com/kummahiih/python-lattice-filtration-equations/pull/291).
