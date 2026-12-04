# Corpus D: local deductions from factored lattices

In this complete workload, the graph presentation is 4,112 bits longer than factored conventional.

D is a separate workload, not an extension of C. All six registered
judgments and all four family/sign cases are included. Both method
families start with the same factored inputs.
This applies the project's MDL-inspired definition-ranking protocol:
hold the judgments fixed, then charge each vocabulary and its uses.

| Presentation | Encoded bits | Difference vs. conventional | Record-body tokens | All-record tokens |
| --- | ---: | ---: | ---: | ---: |
| Factored conventional | 27,928 | +0 | 1,070 | 1,167 |
| Factored category equations | 32,040 | +4,112 | 1,185 | 1,295 |
| Hybrid | 33,008 | +5,080 | 1,236 | 1,344 |

The source-normalized Anthropic lane is not applicable to D.

Counting just records of kind proof, the conventional, graph and
hybrid streams contain 542, 479 and 530 body tokens respectively.
The graph proofs use 63 fewer tokens, but the two graph rules add
178 tokens to either graph-using presentation. This is a token ledger,
not an additive decomposition of the encoded bit differences.

## What had to be expanded?

| Number of two-row blocks | Family | Conventional entries | Graph entries | Dense reference |
| ---: | --- | ---: | ---: | ---: |
| 2 | F | 6 | 6 | 10 |
| 2 | B | 6 | 6 | 10 |
| 2 | S(-1) | 6 | 6 | 10 |
| 2 | S(+1) | 6 | 6 | 10 |
| 8 | F | 6 | 6 | 136 |
| 8 | B | 6 | 6 | 136 |
| 8 | S(-1) | 6 | 6 | 136 |
| 8 | S(+1) | 6 | 6 | 136 |
| 32 | F | 6 | 6 | 2,080 |
| 32 | B | 6 | 6 | 2,080 |
| 32 | S(-1) | 6 | 6 | 2,080 |
| 32 | S(+1) | 6 | 6 | 2,080 |

Both lazy evaluators demand the same six unordered Gram entries on
the two queried rows and the eliminated row, including zeros. Neither
constructs the coefficient table or full Gram. This is parity against
a factored conventional baseline, not a graph speedup or a lower bound.

The graph's private rectangles make the structural exclusion visible:
irrelevant copies do not contribute any common feature. Conventional
direct sums give the same exclusion. The bridge control shows why
the touched quotient entries cannot be read from its principal
submatrix: the projection produces a negative cross correction.
The signed controls use the same support but different payloads.
A graph that records only support cannot decide that split.

## Reproduction

Review commit: `8ab6be498c9e4afab8c094385ce5ec22f4324a22`. Accepted freeze merge: `885a4eec8316a0e946b9f3d18ffb6947bbf9f1d1`.
Two clean pinned Python 3.12 environments agreed on the complete
[raw JSON](results.json), including a separate byte encoder check
for each lane using the prescribed lexer. From the exact accepted
merge, install the pinned project and run:

    python research/mdl/corpus-d/run_corpus_d.py

The [scope](PROTOCOL.md) was fixed before measurement. The
[pre-score review](REVIEW.md) is a mathematical self-review; exact
Python oracles and scoped Lean arithmetic check selected parts, not
independent refereeing or a whole-corpus Lean size comparison.
The bit counts and the expansion counts are separate diagnostics.
