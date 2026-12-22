# Moving sieve boundaries and the mean square of the Riemann zeta function

**Version 3 · 21 December 2026** · Pauli Rikula · Independent researcher

[certXiv:2612.00135v3](https://certxiv.org/abs/certxiv:2612.00135v3) · [Published v3 PDF](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516861) · [Source of v3](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89)

[v3 PDF, 19 pages](sieve-mean-square.pdf) · [Worked chapter](../../doc/sieve-mean-square.md) · [Literature study](literature.md) · [Twelve references](#references)

[Proof and computation map](CLAIM_MAP.md) · [Lean proof](../../lean/LatticeFiltration/Sieve/MeanSquare.lean) · [Verification ZIP](sieve-mean-square-verification.zip) · [LaTeX](sieve-mean-square.tex) · [BibTeX](references.bib)

**What changed in v3?** At a positive increment the quadratic coefficient of the fractional-part autocorrelation is $-3/4$. We used the other sign in v2. Pages 16–17 derive the correction from the crossing count and from the original formula, then check it against the full integral. The two main theorems are unchanged. The [source guide](EVIDENCE.md) links to the cited passages and gives reproducible comparisons of earlier files.

**Earlier edition** · [certXiv:2612.00135v2](https://certxiv.org/abs/certxiv:2612.00135v2) · [Published v2 PDF](https://certxiv.org/pdf/certxiv:2612.00135v2.pdf) · [Review of v2](https://certxiv.org/abs/certxiv:2612.00135v2#ai-review) · [Source of v2](https://github.com/kummahiih/Probability-root-prime-sieve/tree/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5)

[Finite reconstruction claim in v2](https://certxiv.org/abs/certxiv:2612.00135v2#claim-walker-reconstruction) · [Score characterization](https://certxiv.org/abs/certxiv:2612.00135v2#claim-unique-report-score) · [Root transform](https://certxiv.org/abs/certxiv:2612.00135v2#claim-conditional-root-transform) · [Version 1](https://certxiv.org/abs/certxiv:2612.00135v1) · [Review of v1](https://certxiv.org/abs/certxiv:2612.00135v1#ai-review)

## What does the setup contribute?

The [earlier paper](https://certxiv.org/abs/certxiv:2612.00128v3) asks how far pruning has progressed, given the meeting locations. Here the walkers stay on the original graph. A recorder selects eligible steps and reports which would survive the first sieve step. The observer sees the arrival and reports, while the origin labels remain hidden.

[Chapter CXCII](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md) established the two-walker rule, the limiting transform and the leading crossing count. This paper shows why the rule extends to any fixed number of walkers. Require a symmetric score that gives one point for a single possible origin and keeps the total over all ordered histories bounded as the row grows. The only such score is $(-1)^i$ when $i$ reports are deleted. For two walkers this means adding agreements and subtracting disagreements. Section 5.1 gives a uniform error for the complex transform obtained from a single graph size.

## What can two walkers tell us?

At graph size 12, the eligible origins for arrival 3 are 1, 6, 9 and 12. Two survive the sieve and two are deleted. At size 15 a new origin survives. At size 18 a new one is deleted. The difference changes from zero to one and back to zero.

With independent stationary walks, the probability of two retained reports at a given arrival is the square of a single-walker probability. Taking its root, subtracting the analogous root for deleted reports and multiplying by the total degree gives the difference in counts. Halving the graph size reads the next binary digit. This is the finite result checked in Lean.

## How does zeta enter?

* **One doubling of the graph.** Arrival 3 gains about $X/3$ origins, arrival 5 gains about $X/5$, and so on. Adding these rates explains the logarithm in the weighted Fourier energy $T\log\min(X,T)+O(T)$. Here $X$ is the initial graph size and $T$ is the frequency cutoff. The bit and fractional part have the same leading energy. Their mixed term is $O(T)$.
* **Meetings at an unpaired origin.** Pair consecutive retained and deleted origins. Where one remains, condition on both walkers using it. Spread each selected label uniformly over its cell and change to a logarithmic scale. The Fourier transform of the square root of this density converges uniformly, with error $O(N^{-1/4})$, to the following expression.

```math
\frac{(1-2^{1-s})\zeta(s)}{s\sqrt{\log 2}},\qquad s=\tfrac12+it.
```

* **All scales.** Counting crossings of the fractional part and controlling their overlaps gives the classical two-term zeta mean square with error $O(\sqrt T\log T)$. Section 8.2 isolates the step from a small displacement to a sharp frequency interval.

The order of operations matters. Squaring each row before adding gives a strictly positive sum at every real frequency. Adding phases before taking the magnitude allows cancellation. The limiting transform vanishes precisely at critical-line zeta zeros, since its other factors are nonzero there. This does not locate unknown zeros or rule out zeros elsewhere.

## Reading the revision

| PDF pages | Main question |
| --- | --- |
| 1–2 | Which reports are eligible and what does a probability root count? |
| 3 | Why is there only one symmetric scoring rule with bounded totals and the given normalization? |
| 4–6 | How do two rows change, and what does each factor in the energy integral measure? |
| 7–8 | How do the one-row errors add up? Why do the endpoints matter at size 12? |
| 9–11 | Why does taking a square root produce the exponent one half? Where can cancellation occur? |
| 12–15 | How are overlapping crossings counted and the sharp cutoff recovered? |
| 16 | How do two calculations give the same quadratic coefficient? |
| 17 | How does the coefficient change on a log scale? Can we check the infinite tail? |
| 18 | What does the v2 replay cover? Who contributed to this work? |
| 19 | Where are the twelve cited works? |

The [first local draft](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c61d90d3c3b60db499ae761cc02ddc3a94c544a4/paper/sieve-mean-square/sieve-mean-square.pdf), [original chapter](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c61d90d3c3b60db499ae761cc02ddc3a94c544a4/doc/sieve-mean-square.md) and [published v1 source](https://github.com/kummahiih/Probability-root-prime-sieve/tree/836aa8ec2e570f52679bc5c7260406986146afca) are preserved separately. The earlier label “second draft” predates the first certXiv release.

## Reproduce the results

Run from the repository root with Python 3.10 or later. All three scripts use only the standard library.

```bash
python -I -S -B verify_sieve_mean_square.py
python -I -S -B check_sieve_revision.py
python -I -S -B check_autocorrelation.py
python -B -m unittest discover -s tests -p test_autocorrelation.py
python -B -m doctest doc/sieve-mean-square.md verify_sieve_mean_square.py
(cd paper/sieve-mean-square && sha256sum -c SHA256SUMS)
```

Compare the [exact replay](../../verify_sieve_mean_square.py) with [expected-output.txt](expected-output.txt). It checks 992 odd rows, 62 histograms, 310 doubling prefixes and 145 window evaluations covering 144 distinct pairs. The [numerical script](../../check_sieve_revision.py) checks the finite energy and the histogram transform at a supplied frequency.

The new [full-integral check](../../check_autocorrelation.py) integrates both autocorrelations by periods with rational error bounds. After subtracting the constant, logarithmic and linear terms and dividing by the squared increment, the value at one thousandth lies between −0.749530 and −0.749529. The limit requires the written proof.

The [standalone Lean project](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89/lean) checks `Sieve.MeanSquare.walker_reconstruction` and its supporting theorems with Lean 4.34.0. The stationary interpretation, convergence rate and analytic theorems have written proofs. See the [claim map](CLAIM_MAP.md) for the exact scope.

To typeset the paper, run `pdflatex -halt-on-error sieve-mean-square.tex` three times in the paper directory. The source includes the figures and linked bibliography. To rebuild the verification archive, run `python -B build_bundle.py` in that directory.

## Related work and publication files

[Ordered sieve](../../doc/sieve-family.md) · [Earlier origin experiment](../../doc/sieve-origin-spectrum.md) · [Paper index](../README.md) · [Publication and replay repository](https://github.com/kummahiih/Probability-root-prime-sieve)

This directory mirrors the manuscript in the publication repository. The [journal replay of v2](https://certxiv.org/objects/verifications/job-02e2a0f6b1ba/FYKODVEZEEMGTO2RGHS4YF2MG2/report.json) used that repository's dedicated manifest. The v3 manuscript and third script are separate from that record. The research project has its own Lean build and tests.

## References

The numbers below match the citations in the paper. In the downloaded PDF, select **References on page 19** on the first page or select any citation number to go to its entry.

1. Hardy and Littlewood (1916). [Contributions to the theory of the Riemann zeta-function and the theory of the distribution of primes](https://doi.org/10.1007/BF02422942).
2. Ingham (1928). [Mean-value theorems in the theory of the Riemann zeta-function](https://doi.org/10.1112/plms/s2-27.1.273).
3. Atkinson (1949). [The mean-value of the Riemann zeta function](https://doi.org/10.1007/BF02395027).
4. Montgomery and Vaughan (1974). [Hilbert’s inequality](https://doi.org/10.1112/jlms/s2-8.1.73).
5. Bellemare, Langlois and Ransford (2019). [A positivity conjecture related to the Riemann zeta function](https://doi.org/10.1080/00029890.2019.1651165). [arXiv version](https://arxiv.org/abs/2011.02847).
6. Van der Pol (1947). [An electro-mechanical investigation of the Riemann zeta function in the critical strip](https://doi.org/10.1090/S0002-9904-1947-08920-5).
7. Báez-Duarte, Balazard, Landreau and Saias (2005). [Étude de l’autocorrélation multiplicative de la fonction « partie fractionnaire »](https://doi.org/10.1007/s11139-005-0834-4).
8. Báez-Duarte, Balazard, Landreau and Saias (2003). [Sur l’autocorrélation multiplicative de la fonction « partie fractionnaire »](https://arxiv.org/abs/math/0306251). This version contains Propositions 84–87 and 98.
9. Rikula (2026). [Reconstructing ordered prime sieves from stationary random-walk agreements](https://certxiv.org/abs/certxiv:2612.00128v3).
10. Pitman (1968). [On the behaviour of the characteristic function of a probability distribution in the neighbourhood of the origin](https://doi.org/10.1017/S1446788700006121).
11. Rikula (2026). [Can a sieve measurement produce the critical line?](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md) Chapter CXCII, Sections 2, 4 and 6.
12. O’Donnell (2021). [Analysis of Boolean Functions](https://arxiv.org/abs/2105.10386), Section 1.3.
