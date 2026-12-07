# XX. Off-diagonal Gram entries as category deduction premises

XIX distinguishes known positive, known absent and unobserved
incidences in a finite frame. Its geometric premises are the
certified kernel and exact diagonal row counts. Here we also use
the independently specified off-diagonal overlap as a premise,
before reconstructing the full graph. The original category
operators and observation semantics remain unchanged.

## 1. Saturation of overlap bounds

Let x and y be the incidence bits of two rows in a column v.
The target overlap q is the off-diagonal Gram entry:

$$
q=G_{ij}=\sum_v x_v y_v.
$$

From the current observations and any retained fact about the
product of this pair in this column, obtain a conservative
possible product set S(v) contained in {0,1}. Let l(v) and
u(v) be its minimum and maximum. Every full realization obeys

$$
L=\sum_v l(v)\le q\le\sum_v u(v)=U.
$$

If the target lies outside these bounds, or a product domain
is empty, the prefix proves infeasibility. If q=L, each
difference x(v)y(v)-l(v) is nonnegative, and their sum is
zero. Therefore each difference is zero. The upper-bound
argument is identical with u(v)-x(v)y(v). This is a finite
sum argument, independent of the number of columns.

These are outer bounds: the product sets are computed from
the observed bit domains and retained same-pair product facts.
They need not be jointly attainable. We do not project all
kernel constraints into every overlap bound, nor solve the
full coupled Gram system. Bound saturation is nevertheless
sound for every possible full-Gram realization.

A forced product one forces both bits one. A product zero and
an observed positive partner force the other bit absent. With
neither bit known, product zero means a disjunction: at least
one bit is absent, not that both are absent.

## 2. Kernel-free category differences

Let A={x,y}, universe V={x,y,z,w}, target B of size two,
and independently specify overlap zero:

$$
G=\begin{pmatrix}3&0\cr 0&3\end{pmatrix}.
$$

The unregularized Gram is positive definite, so there is no
kernel premise. The two missing incidences of B cannot be
selected by its cardinality alone. The zero overlap forces
b(x)=b(y)=0; the diagonal then forces all remaining bits one.
The actual construction is a complement of the now known
domain, re-rooted at B. It is an instance of category difference
from the declared universe, not integer subtraction of rows.

    >>> from lattice_filtration_equations.overlap_examples import *
    >>> ps,oracle = check(disjoint())
    >>> [p.status for p in ps], oracle.count
    (['stalled', 'verified', 'verified'], 1)
    >>> ps[2].known_after['b','z'], ps[2].known_after['b','w']
    (1, 1)
    >>> ps[2].metric_certificate() is None
    True
    >>> ps[2].pair_certificate(0,1).pullback() == disjoint().gram
    True

The two-row typed principal inclusion checks the actual metric
against the independent target block, even when there is no
nonzero kernel. It is not a new category rewrite.

For a maximum-overlap example retain A={x,y}, observe b(z)=1,
require size three for B and overlap two with A. The upper
bound is two, so both unknown products at x,y must be one.
The actual positive append is the re-rooted A star minus the
previously known domain of B; its destination set is {x,y}.
The diagonal subsequently forces b(w)=0.

    >>> ps,oracle = check(maximal())
    >>> ps[2].steps[0].inference.bounds, ps[2].steps[0].labels
    ((0, 2), ('overlap-difference',))
    >>> ps[2].known_after['b','w'], oracle.count
    (0, 1)
    >>> ps[2].verify()
    True

The general upper-saturation formula is U minus the union
of the known-zero classes of both rows, the previously known
target domain and any retained product-zero class of this
pair. Here U is the re-rooted universe star, not the scalar
upper bound. All leaves depend only on previous observations
and certified product facts. A fully known partner sometimes
gives the simpler difference used above. Append positive stars
and repair both exposed interfaces; negative facts alone do
not change frozen edges. Every constructed star is independently
checked against the forced positive incidences.

## 3. Product premises cooperate with the collective kernel

A product-zero statement can outlive a scan in which no bit
was forced. For example, under a+b=d+e+2f with a=b=1,
the relation admits (d,e,f)=(1,1,0) or (0,0,1).
A certified d*e=0 eliminates the first and forces the carry.
This is not a category multiplication of two stars: at the
frozen-edge level their intersection is X-(X-Y).

The actual five-row, five-column collective experiment is
specified independently by the five signatures of the weighted
relation in row order a,b,d,e,f. A partial mask is given in
the runnable example, not inferred from the solver output.
The target overlap of B and E is zero. At column y, a=0
and f=0 are observed, so the kernel implies b=d+e.
The fact b*e=0 now forces e=0: if e=1, b=1 by the
integer relation, contradicting the product fact. Both b
and e were initially unobserved there. Bit-only propagation
does not retain the product-zero premise and stalls sooner.

    >>> ex = collective()
    >>> ps,oracle = check(ex)
    >>> ps[1].status, ps[2].status, oracle.count
    ('stalled', 'stalled', 4)
    >>> ('e','y') in ps[1].known_after
    False
    >>> ps[2].products_after['b','e','y'], ps[2].known_after['e','y']
    (0, 0)
    >>> ps[2].result is None
    True

The strict prefix gain is meaningful even without a complete
graph. There really are four full-Gram realizations, so no
completion is guessed. The local proof supplies the negative
incidence; a positive consequence of a product-filtered
kernel premise would be constructed from ternary signature
cells augmented with previously certified product classes.
Those classes are named premises, not hidden output edges.

## 4. Replay and matched controls

The scheduler rescans the certified kernel, diagonals and
then pair bounds. Mode off matches XIX. Mode bits uses pair
bounds but keeps only immediately forced bits. Mode relational
also keeps newly saturated products as separate facts and
filters future kernel patterns by those whose two endpoints
lie in the relation support. Other pair constraints are not
used in that probe. Each accepted step adds a previously
unknown bit or product fact, so the finite scheduler terminates.
The per-column kernel pattern cap is shared by all modes;
the pair scan is analytic, not subject to that cap. A skipped
kernel column remains inconclusive.

A proof replay rederives the exact chosen premise, bounds,
bits and product facts at every prefix, reconstructs the
category syntax, checks all observed edges and interfaces,
and recomputes the full Gram only for a complete assignment.
Verified results also check the independent typed kernel
basis (if nonempty) and pair inclusion. No arbitrary graph
equality, full-Gram completeness or performance claim.

    >>> ex = next(e for e in batch() if e.name=='intermediate')
    >>> ps,oracle = check(ex)
    >>> [p.status for p in ps], oracle.count
    (['stalled', 'stalled', 'stalled'], 2)
    >>> ex = next(e for e in batch() if e.name=='overlap-conflict')
    >>> ps,oracle = check(ex)
    >>> [p.status for p in ps], oracle.count
    (['stalled', 'infeasible', 'infeasible'], 0)

The independent global oracle is used only for the small
experiments, with an explicit 32768-assignment cap for the
collective example; it is not part of local inference. The
regression additionally enumerates 81 ternary masks for each
of three two-row target Grams, checking all verified and
contradictory claims against the independent oracle.
Run python -m lattice_filtration_equations.overlap_examples
for actual premise provenance, bounds, category stars, raw
append, repaired result and counts of kernel patterns,
diagonal checks, row-pair scans, formula cells and global
assignments. These are distinct work measures, not runtime.

Lean proves two-column bound saturation, Boolean product
implications, the weighted carry implication and re-rooted
intersection frozen-edge equivalence. General finite-sum
saturation is argued above, not formalized; the scheduler
and Python correspondence remain outside Lean scope.

## 5. Verified measurements and limitations

[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46914232348)
passed both Python versions (156 unit tests, 802 doctests, all
executable collections and dependency audits) and all six Lean
modules on the first attempt. PR #36 merged only after that
success. Both Python jobs reproduced the following results.
Off, bits and relational are the three matched inference modes.

| Example | Full-Gram solutions | Off | Bits | Relational |
| --- | --- | --- | --- | --- |
| Disjoint | 1 | Stalled | Verified | Verified |
| Maximal | 1 | Stalled | Verified | Verified |
| Intermediate | 2 | Stalled | Stalled | Stalled |
| Overlap conflict | 0 | Stalled | Infeasible | Infeasible |
| Both full | 1 | Verified | Verified | Verified |
| Collective | 4 | Stalled | Stalled | Stalled |
| Width-limited collective | 4 | Stalled | Stalled | Stalled |

In both active modes the kernel-free disjoint and maximal
examples used zero kernel pattern tests, six diagonal checks,
two pair scans and one formula cell. Their completed expression
tree costs were respectively 33 and 34. In the intermediate
case one pair scan yielded no additional bits. The conflicting
case was rejected after one pair scan. The already-deducible
both-full control had cost 49 in all modes; active modes added
a pair scan without any deductive or expression improvement.

| Collective mode | Known bits | Retained products | Kernel patterns | Diagonal checks | Pair scans | Formula cells |
| --- | --- | --- | --- | --- | --- | --- |
| Off | 13 | 0 | 121 | 10 | 0 | 3 |
| Bits | 14 | 0 | 154 | 15 | 11 | 3 |
| Relational | 15 | 7 | 245 | 25 | 25 | 3 |
| Cap-one off | 11 | 0 | 0 | 10 | 0 | 1 |
| Cap-one bits | 14 | 0 | 2 | 25 | 22 | 3 |
| Cap-one relational | 14 | 11 | 3 | 35 | 36 | 3 |

The independent exhaustive oracle examined 16, 8, 16, 8, 16,
32768 and 32768 global assignments for the seven cases respectively.
The collective example is a strict negative-bit prefix gain, not
a demonstration of a shorter completed expression, a unique
full-Gram solution or a faster computation. No strict additional
bit gain occurred in the cap-one relational control, despite more
retained facts. The product-filtered positive signature construction
is implemented, but this collective example does not establish a
positive incidence gained specifically from retaining products.
The measured pair and pattern work increases rather than decreases
here; work counters are not elapsed time or memory measurements.

The finite-sum bound argument guarantees sound inference, not
completeness. The next increment should investigate sound local
projection of certified kernel/product constraints into the pair
bounds, using explicit budgets and reproducible proof provenance.
A useful positive control would be a category construction forced
by that stronger projection but not by XX. A stalled result is
inconclusive unless independently supported by a full-Gram oracle.

**Python example source:** [`overlap_examples.py`](../src/lattice_filtration_equations/overlap_examples.py)
