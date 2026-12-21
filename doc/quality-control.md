# Quality control review

**21 December 2026 · [Reviewed revision c9e98f8](https://github.com/kummahiih/python-lattice-filtration-equations/commit/c9e98f8aa6254c57444e19ddc300ebbc699039ae) · Report only**

Three items deserve attention before relying on new results or cutting a release. An accepted fraction can change the computed Gram matrix, a typed rewrite can pass verification yet fail in a surrounding expression, and the CI audit misses its own installer. The [dependency assessment](vulnerability-assessment.md) gives the advisory evidence and exposure limits. No implementation, tests, pins or workflows changed in this review.

**Follow-up · 22 December 2026.** The [CI audit changes](vulnerability-assessment.md#current-controls) address SEC-01 and SEC-02. The [mpmath minimum](vulnerability-assessment.md#sec-03) addresses SEC-03 for normal installations. The ordering below records the original review. The correctness findings remain open.

## Recommended order of work

P1 covers incorrect results, false assurance at a core verification boundary and the dependency bootstrap. P2 covers narrower failures and gaps in coverage. P3 covers ambiguity and missing regression checks. Priority reflects this project's use of the feature, independent of upstream CVSS scores.

| Order | Priority | Finding | First acceptance check |
| ---: | :---: | --- | --- |
| 1 | P1 | [QC-01](#qc-01) Exact inputs can overflow | Equal rational values give identical counts, matrices and stages. |
| 2 | P1 | [QC-02](#qc-02) Mixed connectors pass typed rewrite checks | Reject a foreign operation set even when it has no edges. |
| 3 | P1 | [SEC-01](vulnerability-assessment.md#sec-01) CI bootstraps the scanner with affected pip versions | Verify the installer before the first network install and audit the scanner separately. |
| 4 | P2 | [QC-03](#qc-03) Sieve roots and frame labels can have different orders | Recover unequal roots in both frame orders. |
| 5 | P2 | [QC-04](#qc-04) Valid paired filtrations fail replay | Accept the documented rank-four result and reject inconsistent records. |
| 6 | P2 | [QC-05](#qc-05) A single row can become a two-row Gram | Reject two indices designating the same row. |
| 7 | P2 | [QC-06](#qc-06) Extraction loses an inserted inverse | Every returned class ID remains extractable in both insertion orders. |
| 8 | P2 | [QC-07](#qc-07) Optimized Python can report success without comparison | A known mismatch cannot produce a pass under either interpreter mode. |
| 9 | P2 | [SEC-02](vulnerability-assessment.md#sec-02) Scanner resolves an affected filelock release | Record and check the complete scanner dependency set for each job. |
| 10 | P2 | [SEC-03](vulnerability-assessment.md#sec-03) Normal installation can retain affected mpmath | A constrained install cannot silently keep 1.2.1. |
| 11 | P2 | [QC-08](#qc-08) Iterators silently change two results | Reusable and single-pass input agree or the latter is rejected. |
| 12 | P2 | [QC-09](#qc-09) Completion replay loses the caller's budget | Reuse an explicit budget and distinguish exhaustion from invalidity. |
| 13 | P3 | [QC-10](#qc-10) Coordinate and voice labels collide | State the indexing rule and test coincident sites and the implicit voice. |
| 14 | P3 | [QC-11](#qc-11) Example and proof coverage is easy to overstate | Check the documented entry points and record exactly which checks ran. |

## Correctness and interpretation

### QC-01

**A fixed-width component inside a Python fraction can change the result.** [word_origins.py, lines 37–48](../src/lattice_filtration_equations/word_origins.py#L37-L48) scales probabilities before converting the product to a Python integer. [probability_root.py, lines 129–146](../src/lattice_filtration_equations/probability_root.py#L129-L146) compares a product with the cutoff. The type check accepts a genuine `Fraction` in both cases. Arithmetic on its stored components can overflow first.

The following comparisons ran on CPython 3.12.16. Here `F` means `fractions.Fraction`. NumPy 2.3.5 supplied a bounded integer for the check only.

| Operation | Python integer component | Same value with a bounded component |
| --- | --- | --- |
| `report_filter(4, 24, ((p, 0), (0, F(1, 4))))` | `p = F(3, 4)` gives diagonal 288, 96 and first direction (0, 1). | `p = F(np.int8(3), 4)` gives 32, 96 and first direction (1, 0). |
| `jump_filter(34, t)` | `t = F(2)` gives diagonal 28 and cross term −12. | `t = F(np.int8(2))` gives diagonal 26 and cross term −10. |

The first table has zero off-diagonal entries, so the two diagonal entries must add up to all 384 ordered reports. The bounded result sums to 128. A runtime warning did not prevent the wrong return value. In the second case the support lost (65, 65) and (67, 67).

**Next change.** Convert numerator and denominator to Python integers before any arithmetic or comparison. [Population recovery](../src/lattice_filtration_equations/population_counts.py#L96-L102) already follows this rule. Use the existing [bounded-integer test pattern](../tests/test_population_counts.py#L136-L152) to avoid adding a dependency. Check the total, support and selected stages as well as the matrix.

### QC-02

**The typed verifier can certify a substitution that breaks composition.** [context_key](../src/lattice_filtration_equations/semantics.py#L10-L24) records the outer operator and the members of the operation set. Converting an empty operation set to a frozen set loses its operator. [TransformationDiagram.check_term](../src/lattice_filtration_equations/transformations.py#L282-L286) checks the outer connector and endpoints. The [rewrite check](../src/lattice_filtration_equations/transformations.py#L340-L344) therefore accepts this pair.

```python
from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.transformations import noncommuting_example

d, _, _ = noncommuting_example()
f = Frame("XYZ")
a = f.C() * d.C("X")
b = d.C() * d.C("X")
print(context_equal(a, b), d.verify_rewrite(a, b))  # True True
print(b * d.C("Y"))                                # succeeds
print(a * d.C("Y"))                                # ValueError
```

Even `d.check_term(f.C("X") * d.C("Y"))` returns true for a foreign frozen edge. This concerns terms assembled from different connectors. The formal graph model assumes a fixed connector.

**Next change.** Enforce the operation-set and per-edge connector conditions already used by [Frame.state](../src/lattice_filtration_equations/categorical_foundations.py#L55-L64). Test the empty and nonempty cases, then check substitution on both sides for accepted rewrites. Preserve the separate checks for graph interfaces, typed paths and commutativity.

### QC-03

**The population example hides a positional mismatch.** The [linked chapter](population-counts.md#L193-L218) uses arrival 3 at cutoff 12. Both roots are 1/23. [SieveArrows.roots](../src/lattice_filtration_equations/filter_arrows.py#L93-L111) always reports R then D. The [default frame](../src/lattice_filtration_equations/filter_arrows.py#L134-L137) follows the adapted basis. [recover_counts](../src/lattice_filtration_equations/population_counts.py#L82-L118) correctly requires frame order.

At `sieve_network(12, [7])` the labels are D then R and the returned pair is (1/46, 0). Passing that pair directly into the chapter's call raises `ValueError`. In frame order the counts at population 46 are (0, 1).

| Check | Result |
| --- | ---: |
| One odd arrival from 3 through each cutoff, cutoffs 3 through 24, draws 1 through 3, direct positional handoff | 111 accepted, 285 rejected |
| Same cases with labels aligned, using both the default and reversed frames | 792 of 792 passed |

For the second row, each root was selected by its side in `frame.labels`. Counts at `mass ** draws` and every marked quotient agreed, including the zero-count case. These are round trips. The root reader itself uses the mass and quotient, so this demonstration cannot independently establish recovery from external observations.

**What held up.** Under uniform sampling, disjoint supports, exact rational roots and the unit offset, the least common denominator determines the minimum population. An identified block with positive count determines the scale. An all-zero block cannot. The [independent enumeration](../tests/test_population_counts.py#L14-L57) covers 714 choices of population and counts, giving 607 root triples. [Lean](../lean/LatticeFiltration/PopulationCounts.lean#L70-L105) proves arithmetic implications under its premises. Constructing the experiment and interpreting the quotient remain separate arguments.

**Next change.** Show the [labelled lookup from the preceding chapter](filtration-words.md#L301-L315). Add unequal, reversed and multiple-arrival cases and a test with externally supplied roots and quotient. Keep the existing equal-root case.

### QC-04

**A constructor returns records that their own verifier rejects.** For [paired_parent_filtration](../src/lattice_filtration_equations/quasicrystal_transitions.py#L20-L28), one correlation of `Fraction(3, 4)` gives vertices (0, 1, 2). The [documented two-pair example](quasicrystal-transitions.md#L53-L65) gives (0, 2, 4). Both return false from `verify()`.

At rank two, both calculations give the same minima and first vector (1, −1). One completes the basis with (0, 1), the other with (1, 0). Both generate the same full lattice. [Structural equality against a single replay](../src/lattice_filtration_equations/crystal_filtration.py#L143-L163) rejects the alternative basis. At rank four the [replay solver](../src/lattice_filtration_equations/crystal_filtration.py#L166-L179) is outside its supported ranks and the verifier converts that condition to false.

**Next change.** Verify the family with its own supported certificate or expose an explicit unsupported outcome. Check the sublattices, saturation and quotient data independently of the choice of complement. Include an altered determinant and an invalid prefix as negative controls.

### QC-05

**Two indices can name the same row.** For the diagram in QC-02, `g = embed_equation(d.C("X") * d.C("Y"))` has Gram `((2,),)`. Yet `g.pair_gram(0, -1)` returns `((2, 1), (1, 2))`. [The distinctness check](../src/lattice_filtration_equations/embedding.py#L39-L46) precedes Python's normalization of negative indices. A one-row matrix cannot contain a two-row principal block.

**Next change.** Define the index domain, check bounds and compare normalized positions. Test both a one-row input and the first/last alias on longer inputs. Compare all accepted pairs against the dense principal block.

### QC-06

**An inserted inverse disappears during extraction.** [The extractor](../src/lattice_filtration_equations/transformation_egraph.py#L108-L133) keeps one cheapest expression per exact typed map. [Syntactic invertibility](../src/lattice_filtration_equations/symbolic_maps.py#L74-L83) can differ between expressions for the same map.

```python
from lattice_filtration_equations.symbolic_maps import atom
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import Lattice, LatticeMap

X, A, Y = (Lattice(label, ((1,),)) for label in "XAY")
def m(source, target, k):
    return atom("m", LatticeMap(source, target, ((k,),)))

g = TransformationEGraph()
g.add(m(X, Y, 2) + m(X, Y, -1))
key = g.add(m(X, A, 1).then(m(A, Y, 1)).inverse())
g.extract(key)  # KeyError on the reviewed revision
```

The sum wins a tie with the composition, then fails the inverse constructor's admissibility test. Skipping that reconstruction leaves the inverse class absent. [solve_maps](../src/lattice_filtration_equations/transformation_egraph.py#L179-L183) has a fallback for its root.

**Next change.** Retain an admissible representative for constrained parents. Check both insertion orders, both cost objectives and equality to each inserted map.

## Verification and API consistency

### QC-07

**Optimization removes the online word verifier's comparisons.** [verify and its command line](../src/lattice_filtration_equations/online_word_lattice.py#L151-L175) count iterations even when `python -O` removes the assertions. With `OnlineWordLattice.append` temporarily mocked to return `(-1, -1)`, `verify(2, 2)` raised `AssertionError` normally and returned `(10, 3)` under optimization. The command then has a path to printing `PASS`. The [standalone paper verifier](../verify_word_lattice.py) uses explicit checks.

**Next change.** Use explicit comparisons or refuse verification when assertions are disabled. Include a subprocess check with a deliberate mismatch in both modes. Keep these checks separate from the number of examples visited.

### QC-08

**Single-pass input changes results without an error.**

- [reference_gram](../src/lattice_filtration_equations/online_word_lattice.py#L107-L116) consumes the word when collecting labels. With `"ab"` the diagonal is (2, 1). With `iter("ab")` it is (1, 1).
- [decode](../src/lattice_filtration_equations/exact_equations.py#L175-L186) scans the selection once per variable. For `f, *_ = shared_cover()` from [the example module](../src/lattice_filtration_equations/exact_equations_examples.py#L66), `f.system.check(f.decode(f.atoms))` is true. Substituting `iter(f.atoms)` gives false.

**Next change.** Materialize once or explicitly require reusable inputs. Test strings, tuples and iterators. Current internal callers use reusable collections.

### QC-09

**A valid completion can be rejected by the next operation.** With `rows = tuple(range(13))` and `C` from a fixed connector, `complete_relations(C(), rows, ("x",), rows, ((1,) * 13,), max_patterns=8192)` has one solution. [Replay](../src/lattice_filtration_equations/graph_completion.py#L97-L134) succeeds at 8,192 patterns. [relation_pullback](../src/lattice_filtration_equations/graph_completion.py#L305-L309) silently uses the 4,096 default and raises `ValueError` for the same certificate.

**Next change.** Let the caller explicitly supply a replay limit while keeping a conservative default. Test both sides of the limit and report budget exhaustion separately from inconsistent evidence.

### QC-10

**Endpoint identity needs two clarifications.** With `_, _, C = geometric_from_operator(2)` and `v = C((1, 2))`, two labelled copies at that point give different results depending on the operation.

- [generator_gram](../src/lattice_filtration_equations/geometry.py#L273-L277) promises distinct labels. For `l(v, "one") + l(v, "two")`, there are two [labels but one coordinate](../src/lattice_filtration_equations/geometry.py#L126-L141), so it returns a one-by-one matrix with entry 5. Document which objects index the matrix before changing behavior.
- [music_notes](../src/lattice_filtration_equations/music.py#L57-L73) gives `v + l(v, "default")` two identical notes in the same voice. [MIDI export](../src/lattice_filtration_equations/music.py#L167-L174) rejects their overlap. Reserve the implicit voice name or distinguish it from an explicit tag. Test the conversion through export.

### QC-11

**A passing workflow has a defined scope.** The [workflow](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c9e98f8aa6254c57444e19ddc300ebbc699039ae/.github/workflows/tests.yml#L57-L242) runs the unit suite, top-level chapter doctests and a named list of modules. For example, the [population chapter](population-counts.md) is doctested, but its `python -m lattice_filtration_equations.population_counts` entry point has no dedicated workflow step. The [Lean job](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c9e98f8aa6254c57444e19ddc300ebbc699039ae/.github/workflows/tests.yml#L271-L276) builds the project and separately replays five named modules. PopulationCounts is in the build. Its Python implementation is outside the proof.

**Next change.** Maintain a list of supported command-line examples and test those commands or document exclusions. Keep build, independent kernel replay, Python tests and evidence from finite experiments separately identifiable.

## Review evidence and limits

- [Baseline CI run 50894636650](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/50894636650) passed on Python 3.10.22 and 3.12.16. Each job reported 1,219 unit tests and 3,826 doctest examples across 226 top-level chapter files. The Lean build completed 160 jobs, including PopulationCounts. These totals describe the reviewed commit.
- The review inventoried the repository tree, inspected imports across 245 package modules, 222 Python test files and 12 root scripts, and compared the workflow, build metadata and pinned dependency with the logs. Detailed checks concentrated on marked populations, graph and map equality, certificate replay, word examples, geometry and music. All 1,219 unit tests passed again locally. The additional examples above ran in a separate Python 3.12.16 source checkout with SymPy 1.14.0, mpmath 1.3.0 and the pinned category package.
- The review did not re-prove the research papers, establish general algorithmic claims, inspect every bundled binary or perform penetration testing. Security coverage is limited to the defensive review and published-advisory checks described in the [assessment](vulnerability-assessment.md). No fixes are included.
