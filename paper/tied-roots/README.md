# Finite-list recovery from a rational observation

[PDF](tied-roots.pdf) · [LaTeX](tied-roots.tex) · [Chapter CCVI](../../doc/tied-roots.md) · [Arithmetic module](../../src/lattice_filtration_equations/tied_roots.py) · [Lean scope](../../lean/README.md#ccvi--finite-list-recovery-from-a-tied-sieve-root)

An exact reading that already exists can recover a finite list and reject small numerical shifts. It misses some single-bit changes. Computing and storing it solely as a checksum is hard to justify. The paper gives two ways to put an existing observation to work and compares them with simpler checks. It is a standalone research draft. The publication files and their version numbers are unchanged.

## Independent implementations

**A record with bit correction and cutoff erasure recovery.** Copy [integrity.py](integrity.py) alone. Both sides must agree on the seven-octet profile in Sections 14–15. An exact tie and an odd row are required. The encoder derives the fraction from the row and cutoff. When retaining a measured reading, compare it with the decoded root before committing the record. A different fraction signals inconsistent input. Here is a complete example for an isolated directory containing that one module.

```python
from fractions import Fraction
from integrity import encode, decode, recover

wire = encode(5, 64)
if decode(wire).root != Fraction(1, 72):
    raise ValueError("Inconsistent measurement")
assert wire.hex() == "820030d54004c2"
one_error = wire[:-1] + bytes([wire[-1] ^ 1])
assert decode(one_error).corrected_position == 1
assert decode(one_error).cutoff == 64
missing = (int.from_bytes(wire, "big") & ~(4095 << 43)).to_bytes(7, "big")
assert recover(missing) == [64]
```

`decode` accepts a bytes object, reports the corrected position or `None` and raises `ValueError` on a detected double flip or format failure. Use it under the at-most-two-flips model. `recover` is a separate operation for a declared erasure at positions 44 through 55, numbered from the least significant bit starting at one. It trusts the other 44 bits, rejects malformed fields and lists matches. Require a singleton. An unexpected error outside either promise can lead to miscorrection. The profile does not authenticate data.

**An existing assignment.** Copy [incidence.py](incidence.py) alone. Keep the exact unpadded bit length, row and rational trusted. The full graph supplies the tie and a second prime assignment supplies the length. For assignment checks, share a feasible base for the intended named totals. An optional extra parity bit must also be trusted. Sections 16–17 describe the frame, linear component test and nearest-word algorithm.

```python
from fractions import Fraction
from incidence import IncidenceCode, length_candidates, recover_cutoff

assert length_candidates(8) == (12, 13)
assert recover_cutoff(8, 5, Fraction(1, 46)) == 12
code = IncidenceCode(12, "10111110")
assert code.nearest("11111111").count == 2
assert code.nearest("11111111", parity=1).word == "11110011"
assert code.valid("11110011")
```

The result contains one minimizing word, distance and number of minimizers. Only correct under a suitable error promise. When `blocks is None`, the disjoint-switch decoder raises `ValueError`. The ordinary margin check remains available. The cutoff and incidence decoders use only the Python standard library. Neither requires a package installation or a theorem prover.

## Exact replay

Recorded with CPython 3.12.16 and pdfTeX 1.40.26. Run these commands from this directory. The first two scripts are independent. The all-input audit imports `integrity.py`, builds its own edge table and bit layout, and computes parity groups separately. The remaining scripts load the arithmetic module directly from the source tree. No network or external data are required.

```sh
python3 -I -S -B integrity.py > /tmp/ccvi-integrity.txt
diff -u integrity.txt /tmp/ccvi-integrity.txt
python3 -I -S -B incidence.py > /tmp/ccvi-incidence.txt
diff -u incidence.txt /tmp/ccvi-incidence.txt
python3 -I -S -B audit.py > /tmp/ccvi-audit.txt
diff -u audit.txt /tmp/ccvi-audit.txt
python3 -I -S -B experiments.py > /tmp/ccvi-results.txt
diff -u results.txt /tmp/ccvi-results.txt
python3 -I -S -B work.py > /tmp/ccvi-work.txt
diff -u work.txt /tmp/ccvi-work.txt
python3 -I -S -B discover.py > /tmp/ccvi-discovery.txt
diff -u discovery.txt /tmp/ccvi-discovery.txt
pdflatex -halt-on-error tied-roots.tex
pdflatex -halt-on-error tied-roots.tex
```

The LaTeX source contains its bibliography. Compile with a full TeX Live installation including Palatino, Helvetica and Latin Modern fonts. No shell escape, figures, generated tables, repository input or BibTeX run is needed.

| Evidence | Scope |
|---|---|
| [integrity.txt](integrity.txt) | Six independent test vectors, all 56 single flips and 1,540 double flips per vector, explicit cutoff erasures, malformed records and an erasure collision when the added residue is removed |
| [audit.txt](audit.txt) | All 1,285,083 admissible pairs through cutoff 4,095, comparing bytes, clean decoding and erasure recovery against a separate implementation |
| [incidence.txt](incidence.txt) | Length inversion through the length at 200, every received word at 12 and every margin test at 18, all free patterns and all single flips from the four assignments at 169 |
| [results.txt](results.txt) | Direct enumeration at the larger endpoint of every edge through 2,519,363, all three search modes on 17,964 inputs, the twelve certificate cases, local correction, query, precision and error tests |
| [discovery.txt](discovery.txt) | Optional ten-hit witness search for target 2,000,000 to 2,100,000 and scale 1 through 60. Allow several hundred MB. The independent completeness check has no discovery restrictions |
| [work.txt](work.txt) | Integer divisions within summatory evaluations and visits of the segmented sieve, excluding other operations |

The inverse grid takes all observed ties through cutoff 300 and all reduced values obtained from numerators 1 to 3 and denominators 1 to 22 times the odd row from 3 to 31. The oracle scans the full admissible range through the independent harmonic cap with index 50. It uses no block pruning or square search. The histograms through 100,000 are local counts. The fault tables use uniform admissible 12-bit cutoffs in row 5, signed shifts, single bit positions or distinct replacements. Invalid destinations count as rejections without wraparound. Joint positions are independent. An erased datum passes a corrupted check if any admissible source has that check. The analytic proofs in Sections 7–9 use a different expanding sample and allow global competitors.

## Formal and integration checks

From the repository root with the usual dependencies installed, run the lattice example, the unit tests and the proof replay.

```sh
python paper/tied-roots/example.py
python -m unittest discover -s tests -p test_tied_roots.py -v
python -m doctest -v doc/tied-roots.md
lake build LatticeFiltration.TiedRoots.Examples
lake env leanchecker -v LatticeFiltration.TiedRoots LatticeFiltration.TiedRoots.Harmonic LatticeFiltration.TiedRoots.Examples
```

The arithmetic proofs use Lean 4.34.0 and the standard library. The original replay used Lake 5.0.0-src+293d5d0. The modules include `#print axioms` checks. Their dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. See the [core](../../lean/LatticeFiltration/TiedRoots.lean), [harmonic cutoff](../../lean/LatticeFiltration/TiedRoots/Harmonic.lean) and [full fibers](../../lean/LatticeFiltration/TiedRoots/Examples.lean). The reference list and its completeness are formal. The optimized search, analytic estimates, ten-hit certificate, error counts, length theorem and two wire decoders are outside that proof.

## Source history for verification

The paper supplies all definitions, proofs and protocol details independently. These notes distinguish the earlier work from the extensions without requiring access to developmental material.

- **Section 4a, Proposition 5a.** The [revision at the merge of PR 1](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/c5fd5552d61a0faa804ee717a9c387334ee1402e/revision/root-tower.tex) and [Recovery.lean](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/c5fd5552d61a0faa804ee717a9c387334ee1402e/lean/LatticeFiltration/Sieve/Recovery.lean) give the population argument, gap rule, uniqueness at row 3 for 1/23 and two witnesses at row 5 for 1/46. The witness theorem does not prove that the two exhaust that fiber. The manuscript and Lean blobs are `99adc63f03dad246235a013dbda5b1f7bd142451` and `131dea5032f6ca5187c1bb21ca9b7fad881e1fa7`. Both agree with the supplement's earlier pin `41ca7eba6460bde897568929ea1209f1d3935c4d`.
- **Separate proposed Proposition 5b.** The supplied `Proposition5b.zip` has SHA-256 `34a99ec9c7065f7286540237d6fba6c2ade9e77ddaa78d81a56192d3637ac6ae`. It supplies the block and prefix arguments, harmonic bound, square windows, hybrid search and six-hit example. Its `CompleteTies.lean` uses a dyadic cutoff, proves the prefix estimate and exhausts the row-5 example. Its independent `python3 -I -S -B recover_ties.py --check` replay covered 7,856 inputs and 2,759,508 observations through 6,000. The separate supplement is unnecessary for any command above.
- **Assignment algorithm.** [CCIV](../../doc/category-equation-roots.md) supplies the fixed-cutoff assignment problem. [CCV](../../doc/component-roots.md) supplies the strong-component test and switch lattice. Their arguments are restated where needed in the paper. Neither changes the full-graph population used by the tied reading.
- **CCVI extensions.** The distance and one-bit results, frequency and payload arguments, ten-hit certificate, comparison of queries and fault models, seven-byte format, length theorem and switch decoding are developed here relative to those inputs. The Lean enumeration uses the harmonic bound with cleared denominators. These attributions concern the inputs and imply no general priority claim.
