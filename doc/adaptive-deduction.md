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

All original pool premises are retained. Fully resolved premises are
checked after every forced prefix, including after the last row is inferred. Each candidate
has integral provenance in the raw rational basis; replay checks
local uniqueness and contextual equality to the independently decoded
step. Recompute the entire Gram and check the typed inclusion on the
independent sparse basis, never on a singular redundant pool Gram.
Graph equality, typed-map equality and geometric isometry remain
different obligations.

## A positive control: choose a union instead of a signature formula

Observe C={x}, E={y}, B={z,w}, A={x,y,z,w}. The target Gram independently
specifies the missing D, and its kernel gives two competing premises:

$
a-b=d,\qquad c+e=d.
$

Both have support three and squared coefficient length three. Fixed
lexicographic order in the frame c,e,a,b,d selects the difference
premise. The generic signature construction uses the universe and both
known stars. The other premise gives the original category expression
C(d)*C(x)+C(d)*C(y), after re-rooting the observed C and E. These are
disjoint, so the union is uniquely forced. The adaptive policy compares
actual syntax rather than choosing an arbitrary tie between geometric
lengths.

    >>> ex = competing_formulas()
    >>> programs,control = compare(ex)
    >>> fixed,adaptive = programs[2:4]
    >>> fixed.deduction.steps[0].rule, adaptive.deduction.steps[0].rule
    ('signature', 'disjoint-union')
    >>> metrics(adaptive)[-1] < metrics(fixed)[-1]
    True
    >>> context_equal(fixed.result,adaptive.result)
    True

The improvement is relative to this particular existing synthesis rule,
not to all possible category rewrites: a specialized nested-set
difference rule could express the first premise directly as X-Y.
That is an algebra-first opportunity suggested by the experiment.

## Why adaptive ordering cannot enlarge the consistent local closure

Suppose a fixed pool has at least one global binary solution extending
the observations. If a premise uniquely determines its active unknown
rows from a known set K, enlarge K to a set K' with the values from
that solution. The remaining unknowns of this premise are a subset of
the original ones, so its width cannot grow. Any second completion of
these remaining unknowns, combined with the newly fixed values, would
give a second completion at K, contradicting uniqueness. If no unknown
remains, the premise is already resolved.

Consequently any forced local step stays available (or is already
resolved) at every later consistent prefix. For two terminating
exhaustive rescanning schedules, induct on the steps of the first:
the terminal known set of the second contains the initial known set;
if it contains all earlier discoveries, the next premise either has
no remaining unknowns or would be uniquely decodable there, contrary
to termination. Reverse the roles to obtain equal terminal known sets.
All their inferred values agree with every global solution.

Thus for a consistent system, fixed pool, fixed width, no extra global
probe budget and no elimination fallback, the closure is independent
of greedy ordering. Scheduling optimizes the proof, not deductive
reachability. This argument is mathematical, not yet formalized in
Lean. In inconsistent systems a conflict may occur at different
prefixes; the argument does not assert equal failure witnesses.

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
The batch also includes the competing-formula control above and a
nonempty-kernel stall with a=d+e. In the latter the two columns can be
assigned to the two singleton unknown rows in either order; both
assignments realize the complete target Gram. The scheduler correctly
returns no graph. The four-input target is formed from independent truth-count formulas,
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

### First observed measurements

[Initial PR #30 CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46904461358)
ran the first eight examples successfully on Python 3.12. Lean failed
due to simplifier recursion in the new lemma; a revised tactic is
submitted, not an admitted proof. These counts are observations of
that first head, not claims about the newest head. Each cell below is
(pattern tests, final expression tree cost); a dash means no graph.

| Example | Raw | Sparse | Fixed pool | Adaptive pool | Raw + elimination | Simultaneous patterns |
| --- | --- | --- | --- | --- | --- | --- |
| Adder | 80, 433 | 112, 177 | 112, 177 | 1392, 177 | 80, 433 | 256 |
| Permuted adder | 0, — | 112, 177 | 112, 177 | 1264, 177 | 80, 816 | 256 |
| Cycle | 18, 115 | 36, — | 90, 91 | 480, 103 | 18, 115 | 24 |
| Four inputs | 192, 343 | 192, 343 | 192, 343 | 3136, 343 | 192, 343 | 1024 |

The first four examples each examined 56 kernel combinations in the
sparse and two pool modes, zero in the raw modes. Adaptive did not
improve the full expression on any of these cases; it used fewer
steps on the cycle (2 rather than 3) but a larger expression (103
rather than 91). This is a concrete negative result against the greedy
score as a global objective. It also performed considerably more
pattern probes; these are not elapsed-time measurements. The revised [exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46905039695)
passed Python 3.10/3.12 (138 unit tests and 720 doctests each), Lean,
all executable examples and the dependency audit. Both Python jobs
reproduced the four measurements above and the added controls.
The targeted competing-formula example examined eight combinations
in sparse/pool/adaptive modes. Raw and raw+elimination used no
combination search. Fixed pool and sparse used eight pattern tests,
star cost 25, final tree cost 62; adaptive used 56 pattern tests,
star cost 7, final tree cost 48; raw used eight pattern tests,
star cost 7, final tree cost 48. Simultaneous used eight patterns.
All five sequential programs had one step and the same verified
completed graph. In the nonempty-kernel example the local solvers
stalled with eight pattern tests, or sixteen with elimination,
and the simultaneous control reported underdetermined_by_kernel
with eight patterns. Neither completion is chosen silently.

The exact-head Lean retry was needed because the first attempt failed
to download the pinned bootstrap (HTTP 403); no source changes or
verification bypass were made. PR #30 was merged only after the
successful exact-head run.

**Python example source:** [`adaptive_examples.py`](../src/lattice_filtration_equations/adaptive_examples.py)
