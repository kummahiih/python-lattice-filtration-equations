# Moving sieve boundaries and the mean square of the Riemann zeta function

**Research draft for author review** · Pauli Rikula · 20 December 2026

[Manuscript PDF](sieve-mean-square.pdf) · [LaTeX source](sieve-mean-square.tex) · [BibTeX](references.bib) · [Chapter CXCIII](../../doc/sieve-mean-square.md) · [Literature study](literature.md) · [Claim map](CLAIM_MAP.md) · [Verification ZIP](sieve-mean-square-verification.zip)

A walker arrives at an odd label. The first pruning step splits possible origins into two classes. The difference of their joint meeting probability roots, measured in units of one edge, is the parity of the row length. Reading this bit across cutoffs recovers the fractional part.

The first theorem asks how much of the leading critical-line mean square a finite lattice of these observations can reproduce. The logarithm grows with the smaller of the graph scale and the frequency cutoff. The mixed term for the two signals loses its leading logarithm. The second theorem gives a direct derivation of the classical two-term zeta estimate by counting disjoint crossings and then controlling the overlaps. The paper does not claim a sharper zeta estimate or a result on zero locations.

## Relation to the project

The [ordered sieve](../../doc/sieve-family.md) supplies the graph rule. The [preceding experiment](https://github.com/kummahiih/python-lattice-filtration-equations/blob/cb4ebc39f2782a7c7591a8946c84aaddb6109d81/doc/sieve-origin-spectrum.md) introduces the selected origins and a leading-term argument. This paper includes its own derivation and has no code dependency on the earlier branch. The [published reconstruction paper](https://certxiv.org/abs/certxiv:2612.00128v3) asks which sieve can be reconstructed from walker agreements. Here the sieve is given and the graph size varies.

## Reproduce the checks

From the repository root with Python 3.10 or later, run

```bash
python -I -S -B verify_sieve_mean_square.py
python -B -m doctest verify_sieve_mean_square.py doc/sieve-mean-square.md
python -B -m unittest discover -s tests -p test_sieve_mean_square.py -v
```

Compare with [expected-output.txt](expected-output.txt). The [verifier](../../verify_sieve_mean_square.py) uses integers and rational arithmetic. The [Lean module](../../lean/LatticeFiltration/Sieve/MeanSquare.lean) builds as part of `lake build`. The [pinned code snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/tree/daf6852baf3d1faae0fe3d830a013f6f18aaf6b1) contains the code cited in the paper. Neither replay formalizes the two analytic theorems.

The [archive builder](build_bundle.py) uses only the standard library. Run `python -B paper/sieve-mean-square/build_bundle.py` from the root. The ZIP includes the manuscript source, bibliography, replay script, a single-check manifest, Lean arithmetic file, pinned toolchain, expected output, claim map and internal checksums. Extract into a fresh directory and follow its README. Run `sha256sum -c SHA256SUMS` here to check the repository copies of the artifacts.

## Manuscript and submission notes

The PDF is built from the single LaTeX source including its references and figure. In this directory run `pdflatex -halt-on-error sieve-mean-square.tex` twice with a full TeX Live installation. The BibTeX file separately lists the ten manuscript references. The literature study includes further reading.

The intended subject is number theory (math.NT). Before submitting to [certXiv](https://certxiv.org/submit), review the proof, byline, authorship disclosure and bibliography. Provide the matching PDF and source, the references and a public repository root containing the replay. Use the project root once the changes are on its default branch, or a separately published copy of the extracted verification bundle. The repository manifest includes other papers as well. The ZIP isolates this paper's finite test. This draft has no publication identifier or assigned verification tier.
