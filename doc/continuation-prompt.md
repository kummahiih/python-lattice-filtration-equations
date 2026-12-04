# Research continuation prompt

Checkpoint: 2026-12-04. The MDL experimental phase is archived at
user request. No further MDL experiment, proof translation, or preprint
publication is currently authorized by this prompt.
The user subsequently requested a library application of lazy category
metrics. See [LXXX](lazy-lattice.md) and its use in
[XXXII](degree-laws-translation.md); this does not reopen the archive.

## LXXXVI quasicrystals

[Quasicrystals](quasicrystals.md) adds two exact rank-four cut-and-project
models with an octagonal or circular window, finite labeled category
patches and a reproducible illustration. The physical/internal splitting
is not an integral lattice flag: irreducible rational rotation symmetry
certifies semistability of both weighted parent metrics for all positive
plane weights. This is not a general rank-four solver or experimental
atomic structure. No dependencies or archived work change.

## LXXXV crystal canonical filtrations

[Canonical crystal filtrations](crystal-filtration.md) applies the earlier
Euclidean canonical polygon and primitive covector identities to rational
period lattices of rank at most three. Exact finite primal/dual SVP boxes
produce rank minima; strict hull vertices give saturated stage prefixes.
Rutile and graphite nominal measured cells separate an axial line and
basal plane respectively; reciprocal stages reverse. The hexagonal
transition occurs at (c/a)^4 = 3/4. The motif is not the translation basis;
no physical stability or diffraction-intensity inference is made. No
new dependencies or proof translations are introduced.

## LXXXIV crystal operations

[Crystal operations](crystal-operations.md) add displacement, reflection,
site labeling and symbolic independent-period repetition to the lattice
package. Finite patches retain ordinary category operations and exact
coordinates; whole-crystal linear transforms also act on periods.
The separate geometric normalizer handles affine composition and label
overwrite, with negative controls for noninjective difference rewrites.
This is geometric construction only, not a physical simulation or a
general infinite periodic equivalence algorithm. No dependencies change.

## LXXXIII geometric extension

[Turning and scaling](geometric-terms.md) adds exact geometric operations
`t` and `s` to the lattice package, not the upstream category algebra.
The directed connection product remains unchanged. The geometric
simplifier is separate from ordinary category simplification; zero-scale
difference and different-plane rotation order have negative controls.
The coordinate-span interpretation accepts a certified independent
finite basis and supplies exact Gram and finite projection samples.
It is not the LXXXII pair-feature metric or a general discreteness test.
The [illustrated examples](geometric-examples.md) show finite lattice point
samples; the reproducible SVG uses only the existing dependencies.
No dependencies or archived experiments change. The implementation at
`5445b4e845bd1ac1ca418f9d7cbf0251dd1055f7` passed [CI 47409522491](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47409522491).

## LXXXII research increment

[Exact lattice geometry through symbolic cuts and signed category
equations](symbolic-cuts.md) starts from the live main checkpoint
`4bde3cb83b92c87fc6d49099b2097d196898317b` (successful
[main CI 47378127872](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47378127872)).
The upstream category algebra main was inspected at
`f9fd84e2018e4a9354a45dd47d2aa92a836422d1`; the existing reviewed
dependency pin `77fe468c8b05159eb74de25540d649afc9f26395` is unchanged.

The signed-level theorem holds for positive regularization and
nonnegative pair weights, even on odd cycles. Each signed pair has
common levels and excess levels: equal signs give squares 4 and 1,
opposite signs cancel common levels. The nonnegative differences
give the sum-of-levels inequality; every shortest integral
coefficient vector is ternary. Group positive/negative counts give
an affine triangle objective, so singleton generators or signed
whole groups suffice. An anchored exact group minimum cut solves
the original bipartite problem; complete-graph regularizer capacities
solve the projected proper-group cut. Singleton types are compared
separately. Stoer-Wagner uses scaled integers and keeps symbolic
attaining witnesses; the previous subset method is retained as
`shortest_squared_reference`. Uniform complete bipartite formulas
remain. The original signed objective equals its support cut plus
four times internal same-sign block weight. The support bound can
certify singleton optimality even on odd components; otherwise
the signed search is exact branch and bound with a configurable
group budget. No general polynomial-time signed SVP is claimed.
A triangle of weights 10,10,1 and regularizer 1/10 has exact minimum
43/10, while a binary double-cover relaxed candidate costs 23/10;
the latter loses same-sign energy. A different form
`(2*x-y)**2+(x*x+y*y)/10` disproves general ternary SVP beyond the
equal-magnitude pair-feature hypothesis.

`kernel_quotient()` retains one primitive signed line per
nontrivial bipartite component, no line for an odd component, and
an entire coordinate kernel block for an isolated group. Its rank,
diagonal kernel Gram, projected pairings, pivot representatives,
class tests, primitivity and factored determinant are symbolic.
Zero-dimensional quotients have determinant one and no shortest
nonzero class. The old connected-only `quotient()` contract is
preserved. Component determinants reuse the small constant Gram
and scalar powers; isolated factors disappear directly from the
quotient. The original universal lower bound r is attained
immediately by an isolated generator. Quotient complementary
cuts use the smaller group witness. The bridge determinant update
is proved and independently tested but no cached dynamic solver
is implemented. Nonadjacent equal weighted-neighborhood groups
can merge by coordinate permutation, not by an assertion of
typed-map equality. Symbolic signless Laplacians/equitable blocks
are equally strong; no general compression advantage is claimed.

Implementation verification: initial Python implementation and
tests `f6e296cd6c22ccc608a4bcb399b528676419bda7` passed
[CI 47380466227](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47380466227).
The initial Lean addition `ade3a36f83336b5a3184d5cb611d4f8b72bf6ef0`
failed at signed block aggregation in
[CI 47380810703](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47380810703)
because commuted products were not normalized for omega. The proof
was corrected without changing the statement in
`c654f6b71766ec3f316a8651620fc5a7cb63144f`, which passed
[CI 47381132899](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47381132899).
Lean proves equal/opposite-sign integer magnitude inequalities,
signed block count aggregation, Cartesian size products,
denominator-cleared projected capacities and representative shifts.
The full finite signed-level interpretation, rounding, cut algorithm
and real/integral projection arguments are mathematical proofs in
the chapter, not fully formalized Lean geometry.

The complete implementation/measurement checkpoint
`562057b003222445c59d9b0fcdbeb6a35f029ed1` passed
[exact-head CI 47382626326](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47382626326):
408 unit tests, including five Markdown tests and eight new
signed-cut test methods, 1491 doctests over 99 documents, 80
executable modules on both Python 3.10 and 3.12, dependency
integrity, both security audits, and Lean build. The audits found
no known vulnerabilities in audited packages; the two non-PyPI
project packages could not be audited, so the existing immutable
pin and coverage limitation remain. No audit bypass or pin change.
The chapter records the measured 3.12 job: connected rank
1000019900, 62577490157200000 logical pair features, 201 groups,
2528 weighted blocks, no expanded generators/features/Gram,
51-constant original and quotient witnesses. The disconnected
rank is 1400019903, kernel rank 100000004, quotient rank 1300019899,
with a singleton original witness and three-constant quotient
witness. Both runtimes agree on exact norms; all six overlapping
reference-enumeration comparisons agree. Recorded memory is
tracemalloc peak Python allocation, not RSS. GitHub-rendered math
could not be inspected with the available browser access; source
delimiter/brace/macro checks and Markdown CI are the available
controls.

The documentation-inclusive head
`235f7175d3251a6df4c97ea5a83bb2a2c4db79da` was independently
confirmed on main. Its two successful push runs are
[47383520628](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47383520628)
and [47384032850](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47384032850).
The latter run's checkout logs explicitly identify `origin/main` at
that SHA for both Python jobs and Lean. Each Python job ran 408
unit tests, including the eight signed-cut methods and five Markdown
checks; dependency integrity and both audits passed. Lean built
21 jobs. All workflow jobs, including documentation doctests and
executable examples, succeeded. The immutable implementation
checkpoint above remains the source of the recorded benchmark values.
The comparison from the starting checkpoint to this main head is
21 commits ahead and zero behind, with no archived experiment changes.
An independent exact arithmetic reference check (not a rerun of the
repository suite) passed 3721 signed pair cases, 120 small expanded
ternary versus group comparisons, 90 bounded integer searches and
956 group support cut identities. No duplicate implementation was
introduced during this verification. This record refers to the
verified research head, not to the subsequent documentation-only
commit that records it. See
[main push runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions/workflows/tests.yml?query=branch%3Amain)
for later integration status. Original temporary branch:
`research/lxxxii-signed-cuts-20261204-1646-a7c9`. No PR is authorized.
Preserve concurrent work if main changes. The MDL archive and paper
translation remain untouched; further research is only by user request.

## LXXXI research increment

[Lazy category products](symbolic-group-lattice.md) adds an explicit symbolic
namespace for generator groups, interprets upstream directed block connections
without expansion, and proves the complete bipartite Gram determinant,
primitive signed quotient determinant, and both shortest squared norms.
The real zero-sum/constant split has an integral gluing index; a separate
concavity argument reduces general connected bipartite block cuts to
singletons and whole-group unions. The general enumeration is exponential
in group count, not in expanded rank. Conventional symbolic block and
Laplacian formulations are equally strong; no description-length victory
is established. The upstream pin and archived work remain untouched.

Verification checkpoint: initial candidate fd08213a6d26bc01c07b6f6949768ce1822623c7,
[push run 47375338977](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47375338977): Lean build passed (21 jobs, including the Cartesian aggregation proof), Python dependency audits passed; Python 3.12 unit suite failed due to a keyword-only math.prod argument and a forbidden Markdown spacing command. Both issues are corrected without changing tests or pins. Independent local exact controls passed on 48 complete bipartite parameter cases and 1000 weighted cut objectives. The corrected implementation commit is
`1d2aa92a0767d5a61d1dfcb59cafd7d1057a8aa7`;
[exact-head push run 47375692247](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47375692247)
completed successfully: Python 3.10 and 3.12 each ran 400 unit tests
(including all five Markdown checks and five new symbolic-group methods),
1464 doctests across 98 documents, and 80 executable example modules.
Both pip checks, pinned-source checks and both audit commands succeeded;
no known vulnerabilities were reported for audited packages. The two
non-PyPI project packages could not be audited by the advisory service,
so the upstream source pin and existing coverage limitations remain.
Lean built 21 jobs, including the Cartesian aggregation proof (finite
integer lists, not Euclidean determinant or quotient geometry). The
million-group example reported two stored groups, one directed block,
one weighted block, two diagonal scalars, no expanded generators,
features or full Gram entries, four determinant factors and 32
explicit arithmetic operations for the two-singleton cross query.
Traced peak Python allocation was 49854 bytes (3.10) and 16770 bytes
(3.12); this is not process RSS or a universal bound. GitHub-rendered
math was unavailable for browser inspection; source checks passed.
The final documentation checkpoint requires its own exact-head run
before integration; record the final ref and post-push checks in the
integration report. No PR is authorized. The temporary branch named
research/lxxxi-symbolic-generator-groups was concurrently advanced by
another actor; it was not overwritten. The implementation is on
research/lxxxi-group-cut-factorization.

### Concurrent implementation reconciliation

A second independently implemented LXXXI candidate,
[3f28ae6490353314d1e89076e671d403176b963e](https://github.com/kummahiih/python-lattice-filtration-equations/commit/3f28ae6490353314d1e89076e671d403176b963e),
passed [exact-head CI 47376841860](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47376841860).
Main concurrently advanced to
[6b5b7589ac1fb292bd4fabf265ce9f712575d19d](https://github.com/kummahiih/python-lattice-filtration-equations/commit/6b5b7589ac1fb292bd4fabf265ce9f712575d19d),
whose single symbolic-group implementation had already passed its own
[exact-head branch CI 47376828856](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47376828856).
Both independently obtained the same complete bipartite identities and
whole-group cut theorem. Keep the integrated GroupVector/range-restriction
implementation, not a second API or chapter. Reconcile only the additional
proved integer constant-value determinant and cut-chord identities in
SymbolicGroupLattice.lean, together with their proof scope. The complementary
identities passed the independent candidate's Lean build. The new
reconciliation head requires its own Python, documentation, example,
audit and Lean verification before a lease-checked fast-forward to main.
No dependency pins, existing assertions or archived experiments change.
Use the [main push runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions/workflows/tests.yml?query=branch%3Amain)
to verify the final head rather than assuming these historical runs cover it.

## Established work

The repository contains chapters I–LXXXII, mathematical translations,
exact Python examples, graph and typed-map certificates, and scoped
Lean proofs. The original paper's canonical filtration section and
selected related structural proofs are documented in the
[source proof index](source-proof-index.md). The corpus selection and
coverage are in the [MDL manifest](mdl-corpus-manifest.md).

The completed A–E comparison experiments, original and revised proof
packets, and raw measurements are indexed in the
[MDL archive](../research/mdl/README.md). Preserve their files, immutable
freeze commits, and reproduction commands. Keep regression tests and
CI enabled; archiving experiments does not mean deleting tests.

## Interpretation

The measured category-equation presentations did not beat the matched
conventional presentations under the declared encoder. These are
preliminary measurements of particular proof packets, not proof of
minimal description length or a definitive rejection of the notation.
User review exposed duplicate definitions and deductions, missed
shortcuts, and difficulty choosing graph notation only when useful.
The optimization process has not been independently validated.
The E shortcut-only variant improves the conventional packet by a
deduction that does not require the graph interface.

## Possible next phase, only if requested

Validate the simplification procedure before evaluating the notation
again. Establish a positive control with a provable compression
opportunity and a negative control where graph notation is redundant.
Generate equivalent candidate deductions, track the obligations and
definitions each replaces, remove unused rules through dependency
analysis, and search for globally economical combinations of ordinary
and graph expressions. Account for shared rules once, references,
necessary certificates and notation overhead. Apply comparable
search effort to conventional and hybrid lanes. Verify deductive
equivalence before scoring; freeze scope and encoding first. Preserve
all negative findings. Do not treat this section as an active task.

## Repository discipline

Read live main and current CI before making changes. Preserve original
category-algebra semantics, exposed interfaces, typed-map equality,
metric/isometry and order obligations. Keep the upstream dependency pin
and security audits; do not weaken tests or introduce admitted Lean
proofs. Keep the existing Python 3.10/3.12 unit tests, doctests,
examples, dependency audit and Lean build. Work on a branch and verify
the exact head before integration. Follow AGENTS.md unless the user
explicitly directs a different integration workflow. No publication
without user approval.

## Historical provenance

The [complete previous continuation prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/3bae676950be036fbff3e9892cf992c6ff838fef/doc/continuation-prompt.md)
is preserved at the immutable pre-archive checkpoint. All earlier
instructions and research checkpoints in that history are historical,
not active next tasks.
