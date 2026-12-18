# A Family of Zeta Functions from Random Walks

Pauli Rikula · Independent researcher · Preprint for review · 18 December 2026

[PDF](sieve-family.pdf) · [LaTeX](sieve-family.tex) · [BibTeX](references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Executable chapter](../../doc/sieve-family.md)

Run independent stationary walkers on a graph and look at the times chosen
in advance when they agree. What fraction of agreements occur at the
universal hub? On each graph the reciprocal gives a sum of powers of
relative degrees. Changing the retained edges changes this function.

## What pruning preserves

**Theorem 8 on pages 14–15** reconstructs the original zeta series from
the exact limiting agreement probabilities, even when the vertex labels
and stage are hidden. The proof uses the order in which the primes act.
Each step moves one geometric factor from the sum over surviving integers
into a product over processed primes. The reconstructed function stays
constant while the walker normalizer changes.

- Pages 1–2 derive the same probability law for full divisibility and the least-prime graph.
- Pages 3–4 use the coordinate projections to count surviving edges and derive the series at every stage.
- Pages 5–6 give the expanded least-prime series and its finite correction. At an integer exponent of at least two, its value is one plus the limiting probability that independent uniform integers share a least prime divisor.
- Pages 7–12 explain the limits at one, the minimum constructions, the possible weights and the closest two-walker law in the stated class.
- Page 13 reconstructs real exponents and constructs graphs beyond prime sieves. Pages 14–15 give the inverse calculation and an example where a different minimum assignment breaks the rule. Pages 16–17 describe the evidence and scope.

## Verify the paper

The [standalone verification repository](https://github.com/kummahiih/prime-sieve-functions) contains the complete paper, its numerical replay and the Lean project, including the finite recovery rule, the walker identities and the error bound for the unpruned zeta sum. The paper cites [the exact code revision](https://github.com/kummahiih/prime-sieve-functions/tree/6caf8052b6e1219c2b589efc6972b4980d69399e). In a checkout of that repository run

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
in the paper. No certXiv submission, assigned verification tier, priority
or human peer review is claimed.

## Typesetting and submission materials

Run `pdflatex sieve-family.tex` twice from this directory. The single source
includes the bibliography and the plot, which uses PGFPlots. The matching
BibTeX is provided separately for reference checks. The manuscript discloses
AI assistance. Its proposed certXiv category is Mathematics with reproducible
computation (TCB-2). The online verification result is for certXiv to determine.
