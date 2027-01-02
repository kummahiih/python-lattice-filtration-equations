# Second quality control review

**22 December 2026 · [Reviewed revision bf88147](https://github.com/kummahiih/python-lattice-filtration-equations/commit/bf88147392f3c23d0918c0417819f02dcb8a9154)**

[Original review and resolved findings](quality-control.md) · [Dependency assessment](vulnerability-assessment.md) · [Research papers](../paper/README.md)

**Status on 2 January 2027.** PRs #338–#343 resolved QC-12 through QC-17. See the [third review](quality-control-third.md) for the next findings. The order and priorities below refer to 22 December.

## Order of work

The first review's QC-01 through QC-11 are implemented. The following findings were open at the start of this review. QC-12 and QC-13 extend the exactness and connector checks beyond the original entry points. P1 denotes a wrong result or false assurance at a core boundary, P2 a more limited numerical or certificate defect, and P3 a regression coverage gap.

| Order | Priority | Finding | First acceptance check | Paper revision indicated |
| ---: | :---: | --- | --- | --- |
| 1 | P1 | [QC-12](#qc-12) Core exact rational arithmetic can wrap | The map 127 on a unit lattice is not an isometry, independently of the integer component type. | No; highest priority to recheck after fixing. |
| 2 | P1 | [QC-13](#qc-13) Completion accepts a mixed connector | Reject foreign operation sets and edges before reading the incidence patterns. | No. |
| 3 | P2 | [QC-14](#qc-14) Direct factored quotients use floats | Direct and cached integer-valued oracles both return the exact 8/3 quotient entry. | No. |
| 4 | P2 | [QC-15](#qc-15) Deduction replay ignores intermediate evidence | Change each recorded union, difference, star or raw term independently; reject the altered record. | No. |
| 5 | P2 | [QC-16](#qc-16) Single-pass alphabets silently reduce finite checks | The same alphabet as a string, tuple or iterator visits the same nonempty words. | No. |
| 6 | P3 | [QC-17](#qc-17) Observable replay is missing from automated paper coverage | Run the documented script and compare its output with the archived transcript. | No. |

**Publication assessment.** No finding presently demonstrates a wrong theorem, displayed paper result or archived computation. That is not a new proof of any paper. QC-12 is especially important because downstream arithmetic certificates trust exact lattice determinants and pullbacks. Before declaring it resolved, replay the paper checks with the fix in place and compare the results with the reviewed tree. If a published value or evidence artifact changes, investigate it and decide whether a paper or archive revision is required.

## Confirmed correctness findings

### QC-12

**The core exact-rational boundary retains fixed-width integer components.** [The rational matrix reader](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/dual_examples.py#L23-L29) and [the typed matrix reader](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/transformations.py#L27-L33) reconstruct each entry with `Fraction(x)`. That constructor can retain the original numerator and denominator types. A genuine fraction with a bounded numerator therefore passes validation, but multiplication can wrap before reduction. This is the same input class as QC-01, now at the more widely used lattice/map boundary.

The following ran with CPython 3.12.16 and NumPy 2.3.5 (used to demonstrate the issue, not proposed as a dependency).

```python
from fractions import Fraction as F
import numpy as np
from lattice_filtration_equations.transformations import Lattice, LatticeMap

u = Lattice("U", ((1,),))
v = Lattice("V", ((1,),))
bad = LatticeMap(u, v, ((F(np.int8(127)),),))
print(bad.pullback(), bad.is_isometric_embedding)
# ((Fraction(1, 1),),) True
# Exact pullback is ((Fraction(16129, 1),),); the map is not isometric.
```

| Check | Native integer fraction | Equivalent bounded-component fraction |
| --- | --- | --- |
| Determinant of diagonal Gram (100, 100) | 10000 | 16 |
| `Lattice` on diagonal Gram (12, 12) | Accepted, determinant 144 | Rejected as nonpositive |
| Compose maps with coefficient 20 twice | 400 | -112 |
| Isometry test for coefficient 127 between unit lattices | False | True |
| `degree_compare([(F(10), 2)], 100)` | 0 | AttributeError: numerator has no bit_length |
| `allocation(100, F(3, 4))` in the sieve family | 44 children of row 2 | 43; child 96 is moved instead |

The last two checks use [the degree-certificate exact reader](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/geometric_certificates.py#L21-L24) and [sieve-family allocation](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/sieve_family.py#L64-L81). Overflow warnings did not prevent the wrong results. The false isometry also reproduces without NumPy using the original review's [bounded-integer test pattern](../tests/test_population_counts.py): `Fraction(Byte(255))` wraps its square to one.

**Recommendation.** Establish one exact-rational normalization rule using native Python integer numerator and denominator before any arithmetic, validation comparison or bit-budget computation. Apply it at the primitive matrix and metric boundaries, then inventory readers which accept `Fraction` directly, including degree products, lazy metric inputs and probability allocation. Preserve integer-only domains. Test the returned determinant, map composition, pullback and rejection of the false isometry, not merely whether construction succeeds. Use native integer and bounded-component fractions of identical value, with no additional runtime dependency.

**Paper impact.** The mathematical formulas assume exact arithmetic. The standalone paper verifiers use native integers and fractions and the checks listed below passed; no published counterexample is established. This finding can invalidate downstream *Python* certificates for affected inputs, so it is the first fix and warrants the combined paper replay before release.

**Correction and verification (QC-12).** The six reported failures reproduced on
CPython 3.12.16 with the pinned category package and NumPy 2.3.5; the
standard-library-only bounded `Byte` reproduction gave a false isometry for
coefficient 255, determinant 16 instead of 10000, and composition 144 instead
of 400. The new regression suite failed before the change and passes after it.
It checks bounded numerators and denominators, integer maps, determinant,
pullback, composition, inverse, pairing, sparse and lazy metric queries,
degree products with negative exponent, sieve allocation, and rejection of
inexact or inadmissible inputs. The NumPy reproductions are investigative only;
no dependency or lockfile changes were made.

The shared normalization reconstructs Fraction components using native
integers. The source inventory searched Fraction imports, constructors (also
aliases and mapping calls), explicit rational type checks, numerator and
denominator consumers, exact matrix/metric readers and scalar/vector
arithmetic. Changes cover dense and sparse Gram, typed maps, factored and lazy
metrics, geometry, degree/height/polygon comparisons, probability allocation
and the additional direct readers found by this inventory; integer-only
validation is unchanged. The QC-01 population and rounding readers already
convert components. Direct factored quotient queries remain the subject of
QC-14. This is a source inventory and targeted regression suite, not a
formal proof of all Python entry points or all manually assembled certificate
records; oracle implementations themselves must compute their entries exactly.

All ten root-level `verify_*.py` scripts ran under `python -I -S -B` on the
reviewed and corrected trees; every stdout matched byte for byte. The
root-tower, observable and mean-square outputs also matched their recorded
transcripts. The full local unit discovery passed (1,260 tests; started before the final lazy/reciprocal changes, which received focused reruns). The top-level chapter doctests passed locally (3,916 examples in
229 files); the focused lazy and reciprocal tests and chapter doctests also
passed after the final boundary changes. Python 3.10, the dependency audit,
example commands and Lean build/kernel replay are required on the exact PR
head via the unchanged Tests workflow. CI evidence must be checked before
merge. Rendered review Markdown was not inspected locally.

**Publication decision.** No paper, theorem, formal proof, published computed
value or verification archive is changed: the package's exact-arithmetic
implementation is corrected to meet its existing mathematical assumptions.
The identical standalone results support only the checks actually exercised.
No external archive re-verification or new mathematical proof is claimed.

### QC-13

**The graph-completion frame does not check connector coherence.** [The completion reader](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/graph_completion.py#L35-L55) checks endpoint atoms, but discards the frozen edges' connector information. QC-02 fixed this kind of mismatch at the typed rewrite boundary, not the completion boundary.

```python
from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.graph_completion import complete_relations

f, g = Frame("ax"), Frame("ax")
bad = f.C() * g.C("a")
r = complete_relations(bad, ("a",), ("x",), ("a",),
                       ((1,),), residuals=((0,),))
print(r.status, r.verify())  # unique True
g.state(r.result)           # ValueError: Expected all operations on the frame connector
```

The example has no frozen edges: its outer connector is g's, but its empty operation set belongs to f. With residual 1 instead, reconstruction fails when it tries to add an edge on g's connector. The result therefore does not have the ordinary fixed-connector semantics required for further composition.

**Recommendation.** Use the same identity checks as `Frame.state` and `TransformationDiagram.check_term` before incidence extraction. Test both foreign empty operation sets and nonempty foreign frozen edges. Reject malformed originals at construction and during replay while retaining valid same-connector completions. A graph-only numerical incidence reader can document its broader domain separately.

**Paper impact.** The formal graph model fixes one connector. The defective input violates that premise; no change to the mathematical result is indicated.

**Correction and verification (QC-13).** The reported empty foreign operation
set reproduced `unique True` and then failed `Frame.state`. A regression test
failed for all three malformed inputs before the correction: the empty foreign
set, a nonempty mixed product, and a foreign frozen edge inserted into an
otherwise local set. `_frame` now checks connector identity on the operation
set and every frozen edge before incidence extraction. Both constructors and
replay share this reader; forged completion records are rejected. The separate
numerical `framed_gram` reader explicitly retains its graph-only domain. The
same-connector completion remains usable by `Frame.state`. All ten graph
completion unit tests and the chapter doctests passed on Python 3.12.16; all
ten isolated standalone verifiers matched the QC-12 baseline byte for byte.
The full Tests workflow (Python 3.10/3.12, audit, sample modules and Lean) must
pass on the PR head before merge. Rendered review Markdown was not inspected.

**Publication decision.** No paper, theorem, proof, published computational
result or archive requires alteration: mixed connectors violate the formal
fixed-connector premise; the finite incidence calculation is unchanged.

### QC-14

**A direct factored Gram query returns approximate floats instead of exact rationals.** [quotient_restriction](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/factored_lattice.py#L131-L143) divides the oracle's entries directly. The existing controls wrap the graph entry function in `LocalOracle`, which converts values to fractions. A direct integer-valued entry function is also natural for this API.

```python
from lattice_filtration_equations.factored_lattice import (
    Family, WeightedGraph, quotient_restriction, quotient_answer,
)

f = Family("F", 2, rho=2)
g = WeightedGraph.from_family(f)
print(quotient_restriction(g.entry, 1, (0, 2)))
# ((2.6666666666666665, 0.0), (0.0, 3.0))
print(quotient_answer(f))
# ((Fraction(8, 3), Fraction(0, 1)), (Fraction(0, 1), Fraction(3, 1)))
```

**Recommendation.** Normalize all queried exact values before division, and reject inexact oracle values rather than silently accepting floats. Test the direct graph method as well as the cached oracle in [the factored lattice tests](../tests/test_factored_lattice.py). The corrected routine should retain the local-query count and support rational regularizers.

**Paper impact.** This is a package-level exactness defect in the local query API. The existing documented cached example and its closed calculation agree exactly. No paper result is contradicted.

**Correction and verification (QC-14).** Reproduced the direct integer-oracle
result 2.6666666666666665 instead of 8/3; the cached path gave the exact result.
All scalar queries at the pivot, cross entries and retained entries now use
the shared exact reader before arithmetic. LocalOracle and block restriction
also use the exact reader, rejecting floats, strings and Boolean values rather
than coercing them. New tests failed before the change and passed after it:
all registered families with integer and rational regularizers agree with the
closed result for both direct and cached queries; six cached entries are still
requested. Invalid values at each query role and a nonpositive pivot are
rejected. All 15 factored tests, chapter doctests and ten isolated standalone
verifiers passed locally on CPython 3.12.16; stdout is byte-identical to the
reviewed baseline. Full exact-head Tests workflow required before merge;
rendered review Markdown was not inspected.

**Publication decision.** No paper, theorem, proof, published computational
result or archive requires alteration. The mathematical Schur complement and
existing cached example are unchanged; the direct API now respects them.

## Certificate and verification findings

### QC-15

**The balanced and carry deduction records can report verification success with false intermediate terms.** [BalancedDeduction.verify](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/graph_completion.py#L215-L226) checks the finite completion and final result, but not the recorded union, intersection, difference, inferred star or raw term. [CarryDeduction.verify](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/graph_completion.py#L360-L369) likewise ignores its two stars and raw term.

```python
from dataclasses import replace
from category_equations import from_operator
from lattice_filtration_equations.graph_completion import (
    example, balanced_deduction, carry_example, carry_deduction,
)
from lattice_filtration_equations.semantics import context_equal

for make, deduct, field in (
    (example, balanced_deduction, "inferred_star"),
    (carry_example, carry_deduction, "common_star"),
):
    t, rows, cols, _ = make()
    record = deduct(t, rows, cols)
    _, _, C = from_operator(t.operator)
    altered = replace(record, **{field: C()})
    print(record.verify(), altered.verify(),
          context_equal(getattr(record, field), C()))
    # True True False, in both cases
```

The final graph is still independently checked. The defect is that the intermediate explanatory evidence is not certified, despite being available as named fields in the [chapter](graph-completion.md).

**Recommendation.** Independently reconstruct each claimed intermediate term from the verified original, frame and appropriate relation, or explicitly distinguish a result-only check from a full derivation replay. For a full replay use contextual equality, bind the required relation and row order, and reject altered or missing fields without throwing exceptions. Keep positive and per-field negative controls.

**Paper impact.** No wrong final completion or mathematical identity was found. This is a certificate-scope issue.

**Correction and verification (QC-15).** Reproduced both records returning
true after replacing a star by a contextually unequal empty term. The new
per-field tests failed before the change. Replay now binds each deduction to
its defining relation, zero residuals and unknown positions within its ordered
four-row frame; it independently replays the finite completion and rebuilds
all explanatory terms from the verified original, comparing each using
contextual equality and the final term against the completion result. Missing
fields, incorrect terms, corresponding terms on another connector and a
verified completion of the doubled relation are rejected without exceptions.
Contextually equal alternative syntax is accepted. All eleven graph-completion
tests, chapter doctests, Markdown checks and ten isolated standalone verifiers
passed locally on CPython 3.12.16; stdout is byte-identical to baseline. Full
exact-head Tests workflow required before merge. Rendered review Markdown was
not inspected.

**Publication decision.** No paper, theorem, proof, published computational
result or archive requires alteration. This extends the scope of package
record validation; the independent finite completion and final identities
remain unchanged.

### QC-16

**The finite word checkers consume a single-pass alphabet before enumeration.** In [exhaustive_check](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/optional_factor_examples.py#L74-L82), [degree_root_check](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/optional_factor_examples.py#L154-L161) and [min_gram_check](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/src/lattice_filtration_equations/optional_factor_examples.py#L305-L315), the alphabet is converted to a tuple when creating the frame but the original input is passed to the Cartesian-product loop.

| Call with max_length=2 | Alphabet "ab" | Alphabet iter("ab") |
| --- | --- | --- |
| exhaustive_check | (7, 7) | (1, 1) |
| degree_root_check | (7, 7) | (1, 1) |
| min_gram_check | 6 | 0 |

All calls return normally, even when no nonempty word is checked. This is distinct from QC-08's corrected word and selection readers.

**Recommendation.** Freeze the alphabet once and use that frozen value for each enumeration, or reject single-pass input explicitly. Test reusable and single-pass inputs and validate comparison counts. A deliberately empty alphabet or zero maximum length should have a clearly stated meaning.

**Paper impact.** The default example alphabets are reusable strings. The independent published word-lattice replay passed and is unaffected by this input path.

**Correction and verification (QC-16).** Reproduced counts (7, 7) versus
(1, 1) for the first two checkers and 6 versus 0 for the min-Gram checker
with alphabet `ab` at length two. The new tests failed before the change:
string, tuple, iterator and generator now agree at lengths zero through two
for alphabet sizes one through three, including independently counted visits.
Enumeration uses `Frame.labels`, the single materialized alphabet. An empty
alphabet or zero length includes exactly the empty word for contextual and
degree-root checks, and no nonempty words for min-Gram checks; the empty
frame needs no Gram rows. Negative, noninteger and Boolean bounds and duplicate
labels are rejected rather than silently certifying an unintended domain.
All three new unit tests, both affected chapter doctests, Markdown checks and
ten isolated standalone verifiers passed locally on CPython 3.12.16; stdout
is byte-identical to baseline. Full exact-head Tests workflow required before
merge; rendered review Markdown was not inspected.

**Publication decision.** No paper, theorem, proof, published computational
result or verification archive requires alteration. Reusable default alphabets
and independent paper replay produce the same results; the fix removes false
assurance for one-shot input and makes empty-domain semantics explicit.

### QC-17

**One documented standalone paper replay is not in the tests workflow or unit suite.** The root-tower [replay instructions](../paper/root-tower/README.md#reproduce-the-checks) require both `verify_root_tower.py` and `verify_observables.py`, comparing their outputs against separate recorded transcripts. The [root-tower unit replay](https://github.com/kummahiih/python-lattice-filtration-equations/blob/bf88147392f3c23d0918c0417819f02dcb8a9154/tests/test_root_tower.py#L142-L149) covers the first script only. Repository search finds no invocation of the second script among Python tests or the workflow. The similarly named `walker_observations` example is a different program. The root manifest inventory does not include that script either.

The actual isolated command and transcript comparison both succeeded locally:

```bash
python -I -S -B verify_observables.py > /tmp/observables.txt
diff -u paper/root-tower/expected-observables.txt /tmp/observables.txt
```

**Recommendation.** Add a small regression test running the second script with the same isolated interpreter flags and comparing the exact stdout, or add an explicit pre-install workflow step for both commands and their transcript comparisons. Include the documented standalone paper replay list in the coverage inventory, recording intentional version restrictions. Do not equate example execution with theorem proof.

**Paper impact.** The archived transcript matches. This is an automation and evidence gap only.

**Correction and verification (QC-17).** Reproduced the automation gap:
no invocation in the tests or workflow, although the isolated observable
command matched `expected-observables.txt`. The strengthened inventory test
failed on the previous workflow (four missing standalone scripts and two
commands without all isolation flags). Both Python jobs now replay all ten
root-level standalone scripts before installation, except the sieve-family
script, which retains its documented Python 3.12-only restriction. The two
root-tower commands run in isolation and compare stdout byte for byte with
both checked-in transcripts in CI and unit replay. The inventory includes
all root scripts, the published manifest and documented paper README commands;
negative tests remove the observable command or comparison, or alter the
version restriction, and require rejection. All three inventory tests and
all eight root-tower tests passed locally on CPython 3.12.16; all ten isolated
verifiers matched baseline byte for byte and the three recorded transcripts
(root tower, observable and mean square) matched. The unchanged standalone
programs and archive files are not regenerated. Full exact-head Tests workflow
required before merge; rendered review Markdown was not inspected.

**Publication decision.** No paper, theorem, proof, published computational
result or verification archive requires alteration. This is coverage of
existing finite replay, not an additional mathematical proof.

## Verification performed

- The source checkout was initially at 908e27b (QC-11). The reviewed revision bf88147 incorporates #335, a documentation-only change; the package, tests, paper sources and verifier scripts are identical between those revisions.
- CPython 3.12.16, SymPy 1.14.0, mpmath 1.3.0 and the pinned python-category-equations source at 77fe468 were used locally. All 1,257 unit tests and the top-level chapter doctests passed. The new targeted reproductions are additional checks, not existing regressions.
- All ten root-level `verify_*.py` scripts exited successfully with `python -I -S -B`: arithmetic flag control, divisibility walk, observables, quantum sieve, root tower, sieve amplitudes, sieve family, sieve mean square, sieve walk and word lattice. The root-tower, observable and mean-square outputs matched their checked-in expected transcripts byte for byte.
- Extracted the local arithmetic-flag-control v2 bundle and ran `check_bundle.py` (all three outputs matched). Checked the local quantum-sieve v3 bundle's evidence hashes and ran its four Python commands, including nine unit checks; all passed. Checked the extracted mean-square bundle's hashes and exact replay against its transcript; all passed. The mean-square working-file hash manifest also passed.
- This is a targeted source and API review, with a specific comparison against the published companion evidence stored in this repository. It is not a new security-advisory audit, review of every public entry point, general proof audit, fresh Lean build, external archive verification, or a full independent reconstruction of the papers. Only Python 3.12 was run locally. The earlier merged QC-11 run supplies Python 3.10 and Lean evidence for its own revision.

The original recommendation was to fix QC-12, then QC-13, with one reviewable PR and independently checked counterexamples per finding. This review changes no mathematical code or paper.
