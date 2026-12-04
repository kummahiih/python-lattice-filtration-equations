# Corpus C working packets (unscored)

This is a candidate assembly for source review, not a freeze
or a measurement. It preserves the exact accepted Corpus B
records in each lane. The original source is the PDF at
upstream revision `6bb031d7ecd6f25331359cd20e5d4333f389da9b`,
Git blob `7923d429bb02cff07f82cf4959090bba23b36d74`; see
[SOURCE-CROSSWALK](SOURCE-CROSSWALK.md) and repository source
notices. Source bodies here normalize notation and layout.
They require a final line-by-line alignment check and are not
represented as verbatim or independently verified.

| Block | Proof obligation | Printed source |
| --- | --- | --- |
| C01 | Supplied-form rank-one bound | 15.12 p. 100; necessary 15.9(a) and 15.10–11 |
| C02 | Highest weights, weak filtration criterion, tableau rule | 20.1–20.8 pp. 121–124, dominance from 16.1(b) |
| C03 | Integral semistandard basis, Pieri norm and product | 20.9–20.13 pp. 124–126 |
| C04 | General tensor-product weak Weyl filtration | 20.14–20.16 pp. 126–128 |
| C05 | Rectangular tensor square and chart | 21.1–21.4 pp. 128–131; (16.1) only |
| C06 | Chart coefficient spaces, tensor bounds, orbit and forms | 21.5–21.9 pp. 131–134; necessary condition statements of 19.4 and ambient constant from 14.1 only |
| C07 | Composition, minimal component and tensor powers | 25.5–25.6 pp. 161–162 |
| C08 | Weighted flags, optimum, and an occurring minimal shape | 25.7–25.14 pp. 162–165 |
| C09 | Rank-one degree, transference and maximal slope | structural 25.1(a,b), 25.4, 25.15–25.16 pp. 159–167; 16.1(c), 16.2(a) only |

Scope is fixed by the mathematical goal, not measured length.
The supporting mathematics is identified by the proof obligations.
No rounding, verification algorithm, terminal application, or 25.17
is in the packets. The rational hexagonal example validates the
distinction between an attained flag degree and the polygon, but
is not itself a premise of any scored deduction. A formal proof
size comparison is not yet available; small local Lean lemmas
differ in scope from the full mathematical statements.

The proposed category-only overlay uses typed later-component
selection and retains actual norm/equality deductions. It pays for
the extra rule. The current hybrid **draft** introduces no C-specific
override: the conventional proof already derives the same linear
kernel conditions and incidence alone establishes no new metric
or lattice equality. Review whether either baseline can reuse
additional shared deductions before making this a freeze decision.
No preference in this draft derives from any measured C numbers.

The loader verifies the B digest, record inventories, and forward
dependency closure, without scoring the C records. Passing these
checks does not establish semantic equivalence. Before acceptance,
review each block's hypotheses, conclusions, source-normalization
choices, and charged dependencies across all four presentations.
Pin the accepted review/code snapshot and exact input digests before
running an encoder. The research status remains **unscored**.
