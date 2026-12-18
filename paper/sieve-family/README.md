# One Prime Sieve, a Family of Zeta Functions

Pauli Rikula · Independent researcher · Preprint for review · 18 December 2026

[PDF](sieve-family.pdf) · [LaTeX](sieve-family.tex) · [BibTeX](references.bib) · [Proof and evidence map](CLAIM_MAP.md) · [Executable chapter](../../doc/sieve-family.md)

Both 2 and 3 certify that 6 is composite. Does choosing just one
of them change where two independent walkers are likely to be found
together at a fixed time? It does, even when both choices use exactly
the same number of category products.

## Where the zeta function appears

- Page 2 derives the Riemann zeta function from the full graph. The reciprocal of the limiting fraction of agreements at the hub gives zeta at the number of walkers.
- Pages 3–4 show how pruning changes the series, starting with the effect of processing 2.
- **Page 5, equations (6)–(8)** gives the fully pruned sum, its infinite series and the conditional probabilities. Page 6 explains the limits at one.
- Pages 7–11 give the minimum constructions, characterize attainable weights and compare the two-walker laws. Pages 12–13 describe the checks, references and scope.

## Verify the paper

The [standalone verification repository](https://github.com/kummahiih/prime-sieve-functions) contains the complete paper, its numerical replay and the Lean project, including the finite error bound for the unpruned zeta sum. The paper cites [the exact code revision](https://github.com/kummahiih/prime-sieve-functions/tree/a0c860811523dacd2afd2a0fdf91200dd53c0369). In a checkout of that repository run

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
