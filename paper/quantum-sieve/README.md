# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula · 19 December 2026 · [Zenodo v1 · DOI 10.5281/zenodo.25420109](https://doi.org/10.5281/zenodo.25420109) · [certXiv:2612.00131v1](https://certxiv.org/abs/certxiv:2612.00131v1) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00131v1.pdf) · [Cite this article (BibTeX)](https://certxiv.org/cite/certxiv:2612.00131v1.bib)

## Current published edition

[certXiv:2612.00131v3 · TCB-2](https://certxiv.org/abs/certxiv:2612.00131v3) · [Published v3 PDF](https://certxiv.org/pdf/certxiv:2612.00131v3.pdf) · [Cite v3 (BibTeX)](https://certxiv.org/cite/certxiv:2612.00131v3.bib) · [Pinned v3 manuscript and verification project](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911).

Version 3 was published on 19 December 2026, following v2's extension to optional occupancy of the prescribed supports. At position radii 7–9 and phase radius B ≥ 1, exact recovery needs 3B+2 periods of 30 levels, whereas mutually orthogonal images of the original errors require 4B+2 periods. The revision clarifies the hypotheses and adds Lean corollaries and a 150-level certificate. The article displays TCB-2 and an AI review score of 79/100. It also records a successful Lean 4.34.0 kernel replay meeting TCB-0 requirements at commit `1baefa89b7eceb79ac48fecfc4ed6476cc73d911`; this does not establish full formal coverage of the manuscript or change the displayed article tier.

## Original edition (v1)

The local manuscript, ZIP, Zenodo record and reproduction commands below are preserved for v1. Follow the pinned v3 project's instructions to reproduce the current edition.

[Local PDF](quantum-sieve.pdf) · [LaTeX source](quantum-sieve.tex) · [References](references.bib) · [Verification companion](https://github.com/kummahiih/quantum-sieve-verification) · [Verification-only ZIP](quantum-sieve-validation.zip)

A shift can take 3 to 4, or 5 to 4. How can we tell which shift occurred while keeping an unknown superposition intact? The two logical words use every site whose least prime factor is 3 or the chosen second prime. The occupied sites are prescribed. We can choose their complex amplitudes.

With one step of phase error in either direction and second prime 5, six blocks of 30 levels suffice for position shifts through four steps. The fifth step requires a third band of frequencies. Nine blocks suffice through fourteen steps. A comparison one full block apart prevents fifteen steps at that size. Theorem 2 describes every optimizer for radii 10 through 14. Sections 6–8 change the second prime, determine the minimum period counts for single steps and identify the integer lattice of crossing products.

Sections 1 and 5 of [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements, v3](https://certxiv.org/abs/certxiv:2612.00128v3) supply the first-divisor classes ([source at `99f171f`](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d/paper)). Here recovery concerns a qubit. The [literature survey](../../neighbors.md#quantum-error-correction-on-sieve-supports) explains the existing phase-code mechanism and comparisons with other quantum codes.

## Executable chapters

- [CLXXXVIII](../../doc/quantum-sieve.md) gives the six-block example and coherent decoder.
- [CLXXXIX](../../doc/sieve-periods.md) varies the second prime and computes the crossing lattice.
- [CXC](../../doc/sieve-radius.md) proves the two shift ranges, derives the integer minimum and explains why nine periods stop working.

## Reproduction

The [Zenodo record](https://zenodo.org/records/25420109) includes the [article PDF](https://zenodo.org/records/25420109/files/Quantum_Error_Correction_certxiv_2612.00131v1.pdf?download=1) and the [complete verification project](https://zenodo.org/records/25420109/files/quantum-sieve-verification-v1.zip?download=1). The ZIP contains the manuscript, source and bibliography alongside the code. Its SHA-256 digest is `47a90402bae6d05f30332cd8953961f168be8678670f10be22e1ef8eccc1a202`.

On 19 December 2026, certXiv ran `verify.py` from [commit `0b5d03830f`](https://github.com/kummahiih/quantum-sieve-verification/tree/0b5d03830f61150fe61dc1db9d5adef9e6e79433) in a network-isolated Python sandbox. The [TCB-2 replay report](https://certxiv.org/objects/verifications/job-c701f1950322/B3EMPECZ3W27UI37B6KPNLE44I/report.json) records the successful computation. The [claim map](https://github.com/kummahiih/quantum-sieve-verification/blob/0b5d03830f61150fe61dc1db9d5adef9e6e79433/CLAIM_MAP.md) distinguishes those finite checks from the separate Lean proofs and the arguments in the paper.

From the repository root, use Python 3.10 or later with no additional packages for the verifier. Build the Lean modules with Lean 4.34.0.

```sh
python -I -S -B verify_quantum_sieve.py
lake build LatticeFiltration.QuantumSieve LatticeFiltration.SievePeriods LatticeFiltration.SieveRadius LatticeFiltration.SieveBands
lake env leanchecker -v LatticeFiltration.QuantumSieve LatticeFiltration.SievePeriods LatticeFiltration.SieveRadius LatticeFiltration.SieveBands
```

The [smaller archive cited in Section 9](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5b76b8ed9bb0b372ec05fbcd1114051938f7e5fe/paper/quantum-sieve/quantum-sieve-validation.zip) has a minimal Lean import root, the same four modules, the same verifier named `verify.py`, independent regression tests, an evidence manifest and a claim map. Extract the archive into an empty directory and follow its README. Its SHA-256 digest is `b0438159303cff7042d0b8af34b53307908fe59769aadad4eba8d2be6dc01d3a`.

The [Lean scope](../../lean/README.md#cxc--position-radii) lists the conditional statements. The Hilbert-space argument, general classification and cyclotomic basis proof are written proofs. No resource advantage over codes with unrestricted supports is claimed.

The manuscript includes its bibliography. To rebuild it from this directory run `pdflatex quantum-sieve.tex` twice. The BibTeX file is provided separately for indexing.
