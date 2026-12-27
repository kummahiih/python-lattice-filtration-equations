# The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning

Pauli Rikula · 18 December 2026 · [certXiv v1](https://certxiv.org/abs/certxiv:2612.00128v1)

This is the original edition of [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements](../README.md#reconstructing-ordered-prime-sieves-from-stationary-random-walk-agreements). The title changed in v2.

[PDF](sieve-family.pdf) · [LaTeX](sieve-family.tex) · [BibTeX](references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Executable chapter](../../doc/sieve-family.md)

**Theorem 1** recovers the Riemann zeta series from the ranked limiting
probabilities of where independent stationary walkers agree. The rule
works at every stage of pruning the divisibility graph in increasing
prime order, including full pruning. It requires exact probabilities and
a known number of walkers (at least two). Both the vertex labels and the pruning stage
can be hidden.

The reconstruction separates the processed primes from the integers
that have none of those primes as divisors. Each pruning step moves one
geometric factor from the sum over surviving integers to the product
over processed primes. Equation (1) gives the same zeta function at
every stage.

## Reading guide

- Page 1 states Theorem 1 and the invariant. Page 2 derives the law of agreement locations and the common-neighbor count. Page 3 proves the theorem.
- Page 4 works through the case of two walkers after 2 and 3 have acted. It gives the exact number of ratios needed to detect a finite stage, recovers the weights from scalar moments and shows why the pruning order matters.
- Pages 5–7 compare full divisibility with the least-prime graph and use coordinate projections to count the surviving edges at every stage.
- Pages 8–9 expand the least-prime series and give its finite correction. At an integer exponent of at least two, the series equals one plus the limiting probability that independent uniform integers share a least prime divisor.
- Pages 10–15 examine the behavior at one, the minimum constructions, the possible weights and the closest two-walker law in the stated class.
- Page 16 recovers real powers from integer observations and constructs graphs beyond prime sieves. Pages 17–18 describe the evidence, scope and prior work.

## Verify the paper

The [standalone verification repository](https://github.com/kummahiih/prime-sieve-functions) contains the complete paper, its numerical replay and the Lean project, including the finite recovery rule, the walker identities and the error bound for the unpruned zeta sum. The paper cites [the exact code revision](https://github.com/kummahiih/prime-sieve-functions/tree/03133af32d8eda1e4053cd66fda8486a35d226ea). In a checkout of that repository run

```bash
python3 -I -S -B verify_sieve_family.py
python3 -I -S -B -m unittest discover -s tests -v
bash check-lean.sh
```

The Python checks need only the standard library. The Lean project uses the pinned toolchain and no external packages. The [claim map](CLAIM_MAP.md) distinguishes checked finite statements from the analytic proofs.

## Reproduce the library examples here

With the [project installed](../../README.md#install-and-run) and the
repository's pinned Lean 4.34.0 toolchain available, run

```bash
python -m lattice_filtration_equations.sieve_family
python -m doctest doc/sieve-family.md
python -m unittest discover -s tests -p test_sieve_family.py
lake build
lake env leanchecker -v \
  LatticeFiltration.Sieve.{Arithmetic,Prune,Filters,Packing,Equation} \
  LatticeFiltration.Sieve.{Holding,Loads,Collision,Stages,Capacity}
```

The last line uses Bash brace expansion. The analytic proofs are written
in the paper. The [paper index](../README.md) links to the current edition and verification record.

## Typesetting and submission materials

Run `pdflatex sieve-family.tex` twice from this directory. The single source
includes the bibliography and the plot, which uses PGFPlots. The matching
BibTeX is provided separately for reference checks. The manuscript discloses
AI assistance. The journal recorded TCB-2 for this edition.
