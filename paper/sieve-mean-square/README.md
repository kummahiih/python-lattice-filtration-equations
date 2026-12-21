# Moving sieve boundaries and the mean square of the Riemann zeta function

**Second draft · 21 December 2026** · Pauli Rikula · Independent researcher

[Read the paper](sieve-mean-square.pdf) · [Worked chapter](../../doc/sieve-mean-square.md) · [Literature study](literature.md) · [LaTeX](sieve-mean-square.tex) · [BibTeX](references.bib) · [Claim map](CLAIM_MAP.md) · [Verification ZIP](sieve-mean-square-verification.zip)

## What changes when the graph grows?

Two walkers arrive at 3. At size 12 their eligible origins are 1, 6, 9 and 12. The sieve keeps two and deletes two. At size 15 another retained origin appears. The balance changes from zero to one. At size 18 it returns to zero.

Each arrival has its own schedule. When the graph doubles, arrival 3 gains about a third of the original graph size in new origins, arrival 5 gains a fifth, and so on. Adding these fractions gives a harmonic sum. That is the source of the logarithm in both calculations.

## What the paper proves

1. **A finite graph captures a predictable share of the leading term.** The binary signal and the fractional signal reconstructed from it have the same leading weighted energy, T log min(X,T). Here X is the starting graph size and T is the frequency cutoff. If X grows like the square root of T, the limiting share of T log T is one half. The product of the two signals’ jumps alternates in sign, so their mixed integral loses the logarithm.
2. **The continuous calculation recovers a classical mean square.** Preserving squared length when changing to logarithmic size supplies the exponent one half. Fourier analysis of the fractional signal then gives the Riemann zeta function on the critical line divided by its argument, with a minus sign. Counting the crossings and controlling their overlaps gives the classical two-term mean square with Ingham’s error bound.

These are results about averages. They do not determine the locations of individual zeros. The paper claims no improvement to the classical zeta bound.

## How to read version 2

| Pages | What to look for |
|---|---|
| 1–2 | Where the probability roots come from and how they give binary digits |
| 3–5 | Two rows followed through a doubling, the meaning of each factor in the energy and the count from 10 to 15 |
| 6–7 | Proof of the finite estimate and the change of variables that gives the critical line |
| 8–11 | Disjoint crossings, overlapping crossings and the return to a sharp frequency interval |
| 12–13 | What graph size suffices, verification scope, authorship and linked references |

The [first draft](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c61d90d3c3b60db499ae761cc02ddc3a94c544a4/paper/sieve-mean-square/sieve-mean-square.pdf) and [original chapter](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c61d90d3c3b60db499ae761cc02ddc3a94c544a4/doc/sieve-mean-square.md) remain available. This revision expands the explanation and the finite checks. The two theorem statements and their scope are unchanged.

## Relation to the project

The [ordered sieve](../../doc/sieve-family.md) supplies the graph rule. The [preceding experiment](https://github.com/kummahiih/python-lattice-filtration-equations/blob/cb4ebc39f2782a7c7591a8946c84aaddb6109d81/doc/sieve-origin-spectrum.md) introduces the selected origins and a leading-term argument. This paper includes its own derivation and has no code dependency on the earlier branch. The [published reconstruction paper](https://certxiv.org/abs/certxiv:2612.00128v3) asks which sieve can be reconstructed from walker agreements. Here the sieve is given and the graph size varies.

## Reproduce the checks

From the repository root with Python 3.10 or later, run

```bash
python -I -S -B verify_sieve_mean_square.py
python -B -m doctest verify_sieve_mean_square.py doc/sieve-mean-square.md
python -B -m unittest discover -s tests -p test_sieve_mean_square.py -v
```

Compare with [expected-output.txt](expected-output.txt). The [verifier](../../verify_sieve_mean_square.py) uses integers and rational arithmetic. The [Lean module](../../lean/LatticeFiltration/Sieve/MeanSquare.lean) builds as part of `lake build`. The [pinned code snapshot](https://github.com/kummahiih/Probability-root-prime-sieve/tree/19b1a7071dc4aa542197787511c8ec9dc003402d) contains the code cited in the paper. Neither replay formalizes the two analytic theorems.

The [archive builder](build_bundle.py) uses only the standard library. Run `python -B paper/sieve-mean-square/build_bundle.py` from the root. The ZIP includes the manuscript source, bibliography, replay script, a single-check manifest, Lean arithmetic file, pinned toolchain, expected output, claim map and internal checksums. Extract into a fresh directory and follow its README. Run `sha256sum -c SHA256SUMS` here to check the repository copies of the artifacts.

## Manuscript and submission notes

The PDF is built from the single LaTeX source including its references and diagrams. In this directory run `pdflatex -halt-on-error sieve-mean-square.tex` three times with a full TeX Live installation. The BibTeX file separately lists the ten manuscript references. The literature study includes further reading.

The dedicated [Probability-root-prime-sieve repository](https://github.com/kummahiih/Probability-root-prime-sieve) contains the matching PDF and source, the worked chapter and a standalone certXiv replay. Use that repository root as the public code address. The subject is number theory (math.NT). The proposed check is reproducible code (TCB-2) for the finite results. Version 2 identifies the manuscript draft. A public audit and journal publication are separate steps.
