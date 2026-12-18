# One Prime Sieve, a Family of Zeta Functions

Pauli Rikula · Independent researcher · Preprint for review · 18 December 2026

[PDF](sieve-family.pdf) · [LaTeX](sieve-family.tex) · [BibTeX](references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Executable chapter](../../doc/sieve-family.md)

Both 2 and 3 certify that 6 is composite. Does choosing just one
of them change where two independent walkers are likely to be found
together at a fixed time? It does, even when both choices use exactly
the same number of category products.

- Pages 1–3 define the graph, derive the conditional probability of a shared label and show how the Riemann zeta function arises before pruning.
- **Page 4, equations (6)–(8)** gives the fully pruned finite sum, the first seven prime terms of its infinite series and the limiting walker probabilities in label order. It also gives the limit as the exponent grows.
- Page 5 explains why the pole disappears and why the order of the limits matters at one.
- Pages 6–8 give the minimum product count and characterize the limiting prime weights by coverage inequalities. The construction fixes one parent per composite at every cutoff.
- Pages 9–11 prove the two-walker distance bound and explain the finite checks. The optimization is restricted to uniform moves with a hub and one active prime parent per composite.

## Reproduce the results

The paper cites [the computation and proof sources at revision c8af4c3](https://github.com/kummahiih/python-lattice-filtration-equations/tree/c8af4c3d30e772712641d8d06722119ae59b90d0). The finite replay uses only Python's standard library. Run it from the repository root.

```bash
python3 -I -S -B verify_sieve_family.py
```

The [verifier](../../verify_sieve_family.py) counts the seven prime weights
over a full period of 510,510 integers. It checks the finite-stage coefficients,
the million-label signs and distances, the enclosure of the infinite sum,
and the limiting root bracket. It also checks all quota vectors in a small
block. A wrong rounding or an ambiguous sign fails the run. The root
[replay manifest](../../certxiv.json) includes the four earlier scripts
because automatic discovery is limited to three Python scripts.

With the [project installed](../../README.md#install-and-run) and the
repository's pinned Lean 4.34.0 toolchain available, run

```bash
python -m lattice_filtration_equations.sieve_family
python -m doctest doc/sieve-family.md
python -m unittest discover -s tests -p test_sieve_family.py
lake build
lake env leanchecker -v LatticeFiltration.Sieve.{Arithmetic,Prune,Filters,Packing,Equation,Holding,Loads,Collision,Stages,Capacity}
```

The last line uses Bash brace expansion. The analytic proofs are written
in the paper. No certXiv submission, assigned verification tier, priority
or human peer review is claimed.

## Typesetting and submission materials

Run `pdflatex sieve-family.tex` twice from this directory. The single source
includes the bibliography and the plot, which uses PGFPlots. The matching
BibTeX is provided separately for reference checks. The manuscript discloses
AI assistance. Its proposed certXiv category is Mathematics with reproducible
computation (TCB-2). The online verification result is for certXiv to determine.
