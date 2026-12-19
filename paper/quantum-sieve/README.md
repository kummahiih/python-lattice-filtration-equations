# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula · 19 December 2026

[Paper](quantum-sieve.pdf) · [LaTeX source](quantum-sieve.tex) · [References](references.bib) · [Standalone validation project](quantum-sieve-validation.zip)

A shift can take 3 to 4, or 5 to 4. How can we tell which shift occurred while keeping an unknown superposition intact? The two logical words use every site whose least prime factor is 3 or the chosen second prime. The occupied sites are prescribed. We can choose their complex amplitudes.

With one step of phase error in either direction and second prime 5, six blocks of 30 levels suffice for position shifts through four steps. The fifth step requires a third band of frequencies. Nine blocks suffice through fourteen steps. A comparison one full block apart prevents fifteen steps at that size. Theorem 2 describes every optimizer for radii 10 through 14. Sections 6–8 change the second prime, determine the minimum period counts for single steps and identify the integer lattice of crossing products.

The [earlier sieve paper, v3](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d/paper) supplies the first-divisor classes. Here recovery concerns a qubit. The [literature survey](../../neighbors.md#quantum-error-correction-on-sieve-supports) explains the existing phase-code mechanism and comparisons with other quantum codes.

## Executable chapters

- [CLXXXVIII](../../doc/quantum-sieve.md) gives the six-block example and coherent decoder.
- [CLXXXIX](../../doc/sieve-periods.md) varies the second prime and computes the crossing lattice.
- [CXC](../../doc/sieve-radius.md) proves the two shift ranges, derives the integer minimum and explains why nine periods stop working.

## Reproduction

From the repository root, use Python 3.10 or later with no additional packages for the verifier. Build the Lean modules with Lean 4.34.0.

```sh
python -I -S -B verify_quantum_sieve.py
lake build LatticeFiltration.QuantumSieve LatticeFiltration.SievePeriods LatticeFiltration.SieveRadius LatticeFiltration.SieveBands
lake env leanchecker -v LatticeFiltration.QuantumSieve LatticeFiltration.SievePeriods LatticeFiltration.SieveRadius LatticeFiltration.SieveBands
```

The [archived project](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5b76b8ed9bb0b372ec05fbcd1114051938f7e5fe/paper/quantum-sieve/quantum-sieve-validation.zip) has a minimal Lean import root, the same four modules, the same verifier named `verify.py`, independent regression tests, an evidence manifest and a claim map. Extract the archive into an empty directory and follow its README. Its SHA-256 digest is `b0438159303cff7042d0b8af34b53307908fe59769aadad4eba8d2be6dc01d3a`.

The [Lean scope](../../lean/README.md#cxc--position-radii) lists the conditional statements. The Hilbert-space argument, general classification and cyclotomic basis proof are written proofs. No resource advantage over codes with unrestricted supports is claimed.

The manuscript includes its bibliography. To rebuild it from this directory run `pdflatex quantum-sieve.tex` twice. The BibTeX file is provided separately for indexing.
