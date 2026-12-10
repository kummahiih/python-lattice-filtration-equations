# Independent finite verification — arithmetic flag control

[Working manuscript](arithmetic-flag-control-draft.md) · [Verifier source](../verify_arithmetic_flag_control.py) · [Research roadmap](../doc/arithmetic-flag-control-roadmap.md)

Run from the repository root, without installing the research library or any third-party package:

```sh
python -B verify_arithmetic_flag_control.py
```

The verifier imports only standard-library modules, makes no network requests and writes no files. It uses explicit failures rather than Python's removable assert statements. Its fixtures are fixed and finite; it is not a general-purpose optimizer or a machine-checked proof of the manuscript.

## Local execution and provenance

The complete script was replayed under Python 3.13.5 on 11 December 2026. Its local Git blob was checked against the exact repository blob before execution:

- Git blob: `c160b60893334a4a6b00235d1e0ee6517ba396c1`
- SHA-256: `c2219b1e730d4ad8f68b7e17eeda7c3e745e7367467ec6193a15d1ca421cbb9b`

Output (exit status zero):

```text
Oblique (1,2) flag: minimum 4, one minimizer
Complete cubic flag: minimum 6, two minimizers; 36 planar direction counts
Rank-three block: semistable counts 0,2,0,1; 56 HNF controls
Ambient table: 211 kernel HNFs, 804 ambient HNFs; 4 and 16 minima
Index 8: kernel realizations 8 ambient realizations 80 ambient HNFs 11811
A2/A3/A4 strict, cube ties, rank-four middle-grade instability
PASS — independent finite checks; no general proof or novelty claim
```

Both repository Python CI jobs now run this script before installing dependencies. Both passed at PR #258 exact head `b9bdd14888124af0e2df2f14378867d9087984ba` in [CI run 48664795741](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/48664795741), with Lean also successful. Merged at `26c741f51cb68f7a8c47b8dbef584e930edfe3e3`.

## Independent methods and finite scope

- Full column HNF enumeration with positive diagonal products and bounded upper-row residues, rather than calling the research block optimizer.
- Exact rational determinants, cofactor inverses and Schur complements; no numerical tolerance.
- Complete grade-one boxes for the rank-two and rank-three quotient tests, with the dual-line test for rank-three hyperplanes. Direct compound minors cross-check both grades for the 56 rank-three HNFs.
- Direct rank-four bivector Plucker relation rather than the library's wedge-kernel chart. All proper grades are checked for the fixed root and middle-rank examples. An explicit index-189 restriction has an exact positive-semidefinite root bound.
- Three primitive planar directions at each index 1–12, a cubic complete flag at indices 1–6, and the oblique partial flag at indices 1–4. The displayed rank-three semistable HNFs are checked literally.
- Full ambient HNFs at indices 1–4 and 8, including all cross-block residues. The kernel restriction is read from the actual first four columns in the coordinate-kernel example. All 32 parity classes and the four kernel generators of the congruence witness are checked.
- At ambient index 8 the verifier compares each actual kernel/complement lift family: four index-four kernel restrictions have four lifts apiece, and eight index-eight kernel restrictions have eight lifts apiece.

| Index | Rank-four HNFs | Kernel realizations | Rank-five HNFs | Ambient realizations |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 1 | 0 |
| 2 | 15 | 0 | 31 | 0 |
| 3 | 40 | 0 | 121 | 0 |
| 4 | 155 | 4 | 651 | 16 |
| 8 | 1395 | 8 | 11811 | 80 |

The totals at the listed indices are 1606 kernel HNFs and 12615 ambient HNFs, counted once per index in this table (the script also repeats some enumeration for independent controls). This checks the manuscript's examples and selected exact counting identities, not arbitrary inputs, the general theorem, or the correctness of the separate Python implementation. It does not import Lean or claim a correspondence to its proofs. Final publication artifacts, source audit and immutable archive remain separate tasks.
