# XVII. Adaptive premise selection from category syntax

Start with the actual partial category equation in XVI: three observed
stars, literal I, a terminated boundary, an exposed destination and an
unrelated residual edge. The independently supplied regularized Gram
determines a certified kernel pool, but does not choose a proof order.

For every prefix, a relation c is eligible only when its active unknown
support U is nonempty and within the common local width. At each column v,
compute the residual from the currently known neighborhoods:

$$
b_v=-\sum_{i\notin U}c_i A_{iv}.
$$

Decode the bits in U by enumerating the finite weighted binary sums.
If any column has no choice, the certified prefix proves infeasibility.
If some column has more than one choice, do not infer this group.
Otherwise construct actual re-rooted category stars using the existing
carry, balanced, copy, disjoint-union or signature-cell rules. Check each
star and repair both interfaces. Rank eligible unique deductions by
incremental category tree cost (including append and boundary repair)
divided by the number of inferred rows, then by larger active width,
support, squared coefficient length and lexicographic coefficients.
This is a deterministic greedy policy, not a global shortest proof.

The four possible sums of two binary unknowns are 0, p, q and p+q.
They are distinct when p and q are nonzero, distinct and not negatives
of one another. The converse is not required for local decoding: even
when sums collide, a particular observed residual may have a unique
preimage. Lean proves the sufficient signed-weight condition. This
explains why static short-support scoring alone misses useful premises.

## Actual category expressions and the return path

    >>> from lattice_filtration_equations.adaptive_examples import *
    >>> ex = adder(permuted=True)
    >>> programs,control = compare(ex)
    >>> p = programs[3]
    >>> p.status, p.deduction.verify()
    ('verified', True)
    >>> context_equal(p.result,control.result)
    True
    >>> p.result.sinks == ex.term.sinks and p.result.sources == ex.term.sources
    True
    >>> p.metric_certificate().is_isometric_embedding
    True

For a carry premise, re-root the observed stars X and Y at each missing
row. The exclusive bit is (X-Y)+(Y-X); the carry is X-(X-Y). For a
disjoint-union premise use X+Y. A generic signature-cell term is also
admissible, but actual expression cost can penalize its many repeated
stars. The executable batch prints each chosen integer premise with
its weights, divisor and norm, the inferred category expressions, raw
append and boundary-repaired term. The partial graph and completed
graph are not claimed equal.

All original pool premises are retained and checked after every
forced prefix, including after the last row is inferred. Each candidate
has integral provenance in the raw rational basis; replay checks
local uniqueness and contextual equality to the independently decoded
step. Recompute the entire Gram and check the typed inclusion on the
independent sparse basis, never on a singular redundant pool Gram.
Graph equality, typed-map equality and geometric isometry remain
different obligations.

## Controls and limitations

    >>> ex = cycle()
    >>> programs,control = compare(ex)
    >>> [p.status for p in programs]
    ['verified', 'stalled', 'verified', 'verified', 'verified']
    >>> ex = no_kernel()
    >>> programs,control = compare(ex)
    >>> programs[3].status, programs[3].result is None
    ('stalled', True)
    >>> ex = wrong_metric()
    >>> programs,control = compare(ex)
    >>> programs[3].status, programs[3].result is None
    ('inconsistent_gram', True)

Run python -m lattice_filtration_equations.adaptive_examples. The batch
includes two adders, the cyclic control, a four-input three-stage carry
composition (six missing rows, sixteen observed signatures), and no-kernel,
fractional, incompatible full Gram and incompatible known-block cases.
The four-input target is formed from independent truth-count formulas,
not from solver output. All successful programs are compared with the
simultaneous decoder using the same frame and full target Gram.

Raw, sparse, fixed pool, adaptive pool and raw+elimination share local
width two; sparse/pool/adaptive use radius two and 128 combinations,
while raw uses zero combinations by definition. The simultaneous
control enumerates all missing-row patterns per column. The pattern
count includes ambiguous and failed candidate tests and all eligible
adaptive probes, but not term construction or proof replay. The
expression columns separately count inferred star trees and the final
boundary-repaired tree, not text length or DAG size. The adaptive policy
may do substantially more pattern work than first-success scheduling
and may choose a worse global proof. No speed or memory claim is made.
An empty kernel or width-limited stall is inconclusive, not proof of
ambiguity or infeasibility. Partially observed rows remain unsupported.

The implementation and proposed tests must pass exact-head CI before
merge; local Lean and repository cloning were unavailable.
