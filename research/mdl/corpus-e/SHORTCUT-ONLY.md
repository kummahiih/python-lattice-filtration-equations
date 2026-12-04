# Corpus E follow-up: keep the shortcut, restore conventional expressions

This separate, post-hoc presentation covers all eleven frozen E
judgments, with the same four family/sign cases, supplied factors
and shared mathematical identities. It starts from the graph-from-D
packet and restores conventional expressions wherever the graph form
does not supply a shortcut beyond what the factored conventional
proof already gets. This is not a new workload or a change to the
frozen E comparison.

| Records | What stays or changes |
| --- | --- |
| Locality, entry, private block and bridge | Restore the conventional factored forms. They already select only the needed rows or blocks and do not materialize the full Gram matrix. |
| Signed proof | Restore the local two-row product. The signs have identical support, and only the weighted cross term distinguishes them. |
| One-step quotient | Restore the conventional pivot and sparse row weights. The correction stays local. |
| Staged metric and full determinant | Keep the staged metric and reuse it for the determinant, as in the graph-from-D proof. The same affected block and pivots are already proved with conventional notation. |
| Target statements and other proofs | Unchanged, including the final query, saturation and rank, quotient determinants, quotient in stages, and dual. |

The retained determinant argument uses the already computed two-stage
quotient and the determinant of its pivot block. It does not need the
graph interface. Once the six records are restored, no remaining record
uses either graph rule, so both are removed from this packet. The frozen
graph lane still pays for them. The follow-up contains exactly one
nonbaseline record: the staged determinant proof. No proof is counted
twice and no required conclusion is dropped.

| Presentation | Encoded bits |
| --- | ---: |
| Frozen optimized conventional | 51,088 |
| Frozen optimized graph-from-D | 54,752 |
| Shortcut-only E follow-up | 50,408 |

The follow-up saves **4,344 bits** relative to the frozen graph packet
and **680 bits** relative to the frozen conventional packet. For this
workload, the saving from reusing the quotient is available without
graph notation. This does not rule out a graph-specific shortcut in
another proof, and the score does not measure evaluation time.

## Reproduction

Install the pinned project from a separate clean checkout at E's
accepted merge, `3be7d1fbe1647ca25eb0dfff184aaeb43e294965`, on Python
3.12 with Unicode 15.0.0. From the checkout containing this follow-up:

    python research/mdl/corpus-e/run_shortcut_followup.py /path/to/clean/accepted-e

Two clean accepted checkouts produced byte-identical [raw results](shortcut-only-results.json).
The separate byte encoder agreed and the two frozen payloads matched
the published [E results](PILOT-RESULTS.md). The exact optimized-lattice
tests passed. These checks are not a full formal equivalence proof.
