# Corpus D follow-up: graph notation only for local shortcuts

This post-hoc variant keeps the six registered D judgments, all four
family/sign cases, and the same factored inputs. The substitution was
chosen for its mathematical role, not for whether it lowered the score.

| Judgment | Proof presentation | Reason |
| --- | --- | --- |
| d01-entry | Keep graph | Restrict to the queried rows before joining their features. |
| d02-block | Keep graph | Read one private rectangle; no other copy needs to be generated. |
| d03-bridge | Keep graph | The single added rectangle confines new contributions to two rows; untouched blocks stay private. |
| d04-signed | Restore conventional | The two signs have identical support. The local two-row product gives the necessary cancellation; the graph adds no further deduction here. |
| d05-quotient | Keep graph | The eliminated row's restricted meet identifies the only candidates for the projection correction. Its weights and positive pivot are still required. |
| d06-query | Keep shared mathematics | The same final projection computation was already shared. |

Only the signed proof record, including its citations to other proof
records, is replaced. Both graph rules are still charged. The
conventional signed proof invokes the entry formula, and the retained
graph entry rule proves exactly that same weighted row product. The
substitution derives both signs in a single two-row block. In particular,
the zero correction at negative sign is still proved, not read from
edge support. The shortcuts in the retained graph records avoid
expansion, but the factored conventional baseline has analogous
shortcuts.

| Presentation | Encoded bits | Difference vs. conventional |
| --- | ---: | ---: |
| Factored conventional, frozen | 27,928 | 0 |
| Category equations, frozen | 32,040 | +4,112 |
| Bridge-only hybrid, frozen | 33,008 | +5,080 |
| Graph where it supports a shortcut, follow-up | 32,368 | +4,440 |

The follow-up is 328 bits longer than the frozen graph packet. Both graph
rules are still used, and the metric encodes the whole packet, not just
the length of the substituted proof. This does not revise the frozen
[Corpus D results](PILOT-RESULTS.md), change either evaluator, or imply
an implementation speed difference.

## Reproduction

Set up the pinned project from a separate clean checkout at D's accepted
merge, `885a4eec8316a0e946b9f3d18ffb6947bbf9f1d1`. From the checkout
containing this follow-up, run:

    python research/mdl/corpus-d/run_shortcut_followup.py /path/to/clean/accepted-d

Two clean accepted checkouts produced byte-identical [raw results](shortcut-only-results.json)
with Python 3.12 and Unicode 15.0.0. The separate byte encoder agreed on
all four packets, and the original three measurements matched the
frozen report. The four exact factored-lattice tests passed. These checks
do not establish full formal equivalence of the presentations.
