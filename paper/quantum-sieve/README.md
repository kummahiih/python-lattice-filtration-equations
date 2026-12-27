# Quantum Error Correction on Least-Prime-Factor Supports

This directory contains the **v3** files. See the [paper index for the current edition and proofs](../README.md#quantum-error-correction-on-least-prime-factor-supports).

Pauli Rikula · 19 December 2026 · [certXiv:2612.00131v3](https://certxiv.org/abs/certxiv:2612.00131v3) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00131v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516976) · [Cite v3](https://certxiv.org/cite/certxiv:2612.00131v3.bib)

[Local PDF](quantum-sieve.pdf) · [LaTeX](quantum-sieve.tex) · [References](references.bib) · [Complete v3 ZIP](Quantum-Sieve-v3.zip) · [Verification repository at `1baefa89b7`](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911)

Version 3 was published on 19 December 2026, following v2's extension to optional occupancy of the prescribed supports. At position radii 7–9 and phase radius B ≥ 1, exact recovery needs 3B+2 periods of 30 levels, whereas mutually orthogonal images of the original errors require 4B+2 periods. The revision clarifies the hypotheses and adds Lean corollaries and a 150-level certificate. The article displays TCB-2 and an AI review score of 79/100. It also records a successful Lean 4.34.0 kernel replay meeting TCB-0 requirements at commit `1baefa89b7eceb79ac48fecfc4ed6476cc73d911`; this does not establish full formal coverage of the manuscript or change the displayed article tier.

**Can we recover a qubit without knowing precisely which error occurred?**
For a seven-step position radius and a one-step phase radius there are 45 possible
errors. With vacancies allowed in the least-prime-factor classes of 3 and 5,
150 levels suffice for exact recovery. Every code of that size has overlapping
error images. Distinguishing the original errors perfectly requires 180 levels.
These minima depend on the prescribed supports. A finite GKP code with
unrestricted supports uses 90 levels for the same errors.

[Sections 1 and 5 of the ordered sieve paper](https://certxiv.org/abs/certxiv:2612.00128v3)
supply the first-divisor classes ([source at `99f171f`](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d/paper)).
Sections 2–8 of the quantum paper require every allowed site to be occupied.
Sections 9–12 allow vacancies, derive a criterion based on alternating sites
and determine when overlap is forced, optional or impossible at the minimum.
The [literature survey](../../neighbors.md#quantum-error-correction-on-sieve-supports)
explains earlier examples of nonorthogonal error images.

## Executable chapters

| Chapter | Question |
| --- | --- |
| [CLXXXVIII](../../doc/quantum-sieve.md) | How does a six-block decoder separate two arrivals at the same site? |
| [CLXXXIX](../../doc/sieve-periods.md) | What happens to the period count and the integer crossing lattice when the second prime changes? |
| [CXC](../../doc/sieve-radius.md) | How far can a fully occupied code correct a shift? |
| [CXCI](../../doc/sieve-overlap.md) | Why does identifying every original error cost an extra period in the 150-level example? |

## Reproduction

The PDF, source, bibliography, 14 Lean modules and three Python verifiers
here match [the published evidence commit](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911).
The [certXiv v3 record](https://certxiv.org/abs/certxiv:2612.00131v3)
reports a successful sandboxed Python replay (TCB-2, job `job-a4ba2f56870b`).
The [claim map](https://github.com/kummahiih/quantum-sieve-verification/blob/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/CLAIM_MAP.md)
separates those calculations from the formal declarations and the written proofs.

Run the exact calculations from the research repository root with Python 3.10
or later. All three scripts use the standard library.

```bash
python -I -S -B verify_quantum_sieve.py
python -I -S -B paper/quantum-sieve/check_optional.py
python -I -S -B paper/quantum-sieve/certificate.py
```

The [optional-support check](check_optional.py) runs 1,274 packing tests
and checks the example overlaps and ranks. The [independent calculation](certificate.py)
reproduces [all 15 rank witnesses](certificate-150.txt) and checks the
90-level example at unit radii. The [regression tests](../../tests/test_sieve_overlap.py)
compare the three outputs with the archived transcripts and check the
local files against the submission. The [Lean guide](../../lean/README.md#cxci--recovery-with-overlapping-errors)
states which implications use abstract scalar assumptions. The paper
supplies the complex specialization and the quantum recovery argument.

For a standalone replay, extract [Quantum-Sieve-v3.zip](Quantum-Sieve-v3.zip)
into a fresh directory. Its SHA-256 digest is
`cccfdb33f5982451deefd940b4c72b33ca2fe8310e1e9521846d0cf94a094b74`.
From the **extracted directory**, with Lean 4.34.0 installed, run

```bash
sha256sum -c EVIDENCE.sha256
python -I -S -B verify.py
python -I -S -B run_unit_checks.py
python -I -S -B check_optional.py
python -I -S -B certificate.py
bash check-lean.sh
```

To rebuild the manuscript, run `pdflatex quantum-sieve.tex` twice in
the directory containing the LaTeX source. It includes the bibliography.

## Earlier versions

[Version 2](https://certxiv.org/abs/certxiv:2612.00131v2) introduced
optional occupancy and the cost of orthogonality
([verification commit](https://github.com/kummahiih/quantum-sieve-verification/tree/99fe650c9f5c9729621451a9b3afc3edd923639c)).
Version 3 makes the two overlap claims self-contained, adds the normalized
small-radius example in Lean and gives the individual rank witnesses.

[Version 1](https://certxiv.org/abs/certxiv:2612.00131v1) covers full
occupancy. [Zenodo DOI 10.5281/zenodo.25420109](https://doi.org/10.5281/zenodo.25420109)
archives that edition. The [local verification-only ZIP](quantum-sieve-validation.zip)
also belongs to v1.

Zenodo provides the [article PDF](https://zenodo.org/records/25420109/files/Quantum_Error_Correction_certxiv_2612.00131v1.pdf?download=1) and the [complete verification project](https://zenodo.org/records/25420109/files/quantum-sieve-verification-v1.zip?download=1). The ZIP contains the manuscript, source and bibliography alongside the code. Its SHA-256 digest is `47a90402bae6d05f30332cd8953961f168be8678670f10be22e1ef8eccc1a202`.

On 19 December 2026, certXiv ran `verify.py` from [commit `0b5d03830f`](https://github.com/kummahiih/quantum-sieve-verification/tree/0b5d03830f61150fe61dc1db9d5adef9e6e79433) in a network-isolated Python sandbox. The [TCB-2 replay report](https://certxiv.org/objects/verifications/job-c701f1950322/B3EMPECZ3W27UI37B6KPNLE44I/report.json) records the successful computation. The [claim map](https://github.com/kummahiih/quantum-sieve-verification/blob/0b5d03830f61150fe61dc1db9d5adef9e6e79433/CLAIM_MAP.md) distinguishes those finite checks from the separate Lean proofs and the arguments in the paper.

The [smaller archive cited in Section 9 of v1](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5b76b8ed9bb0b372ec05fbcd1114051938f7e5fe/paper/quantum-sieve/quantum-sieve-validation.zip) has a minimal Lean import root, the original four modules, the verifier named `verify.py`, independent regression tests, an evidence manifest and a claim map. Extract the archive into an empty directory and follow its README. Its SHA-256 digest is `b0438159303cff7042d0b8af34b53307908fe59769aadad4eba8d2be6dc01d3a`.
