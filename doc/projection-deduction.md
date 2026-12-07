# XXI. Projecting collective constraints into overlap bounds

XX used conservative pair-product domains from the currently
known bits and retained same-pair facts. Here certified integer
relations themselves restrict those domains, even if neither
factor is yet individually known. The category operators are
unchanged.

## 1. Sound finite-support projection

For a fixed column v, let S be the nonzero support of a
certified kernel coefficient vector c. Enumerate the binary
assignments on S consistent with the currently observed bits,
the relation and previously certified product facts whose two
endpoints are in S. Denote the resulting finite set F(c,v).
For a pair i,j inside S define

$$
P_{c,v}(i,j)=\lbrace x_i x_j:x\in F(c,v)\rbrace.
$$

Every full-Gram realization restricts to a member of F(c,v),
since the certified kernel relation, observation facts and
retained products are necessary premises. Therefore its
product belongs to every such projection. Intersect these
sets with the prior conservative domain. An empty intersection
is a contradiction; otherwise sum its lower and upper values
as in XX. These remain outer bounds; separate local supports
need not have a jointly consistent choice.

A singleton projected domain is a necessary product even if
the target overlap is strictly inside the sum bounds. At a
saturated bound all other local products are also forced.
A newly forced product is retained separately from bits.
The positive-product rule and the known-positive partner rule
are as in XX. Every new fact is replayed from its exact prefix.
When the local pattern cap is exceeded, a support enumeration
is skipped, not treated as an empty choice set. Its previous
domain is unchanged.

Projecting an individual bit into diagonal bounds is redundant
at the stable prefix of this particular scheduler: if any
enumerated support projects a bit to a singleton, the preceding
kernel-consensus scan already forces it; otherwise intersecting
binary domains cannot tighten that bit. A zero domain is likewise
caught by the kernel probe. Thus no extra diagonal projection
pass is added. A joint projection across several relations
could be stronger, but is not implemented here.

## 2. A positive inference from tighter overlap bounds

Use the weighted category incidence relation

$$
a+b=d+e+2f
$$

on the six declared columns x,y,z,w,t,s. The target is independently
specified by six allowed binary signatures, in row order a,b,d,e,f:

    (1,0,0,1,0), (0,1,0,1,0), (0,1,0,1,0),
    (1,0,1,0,0), (1,1,0,0,1), (1,1,1,1,0)

The actual partial category term has only the independently
observed positives from the following mask; ? means unobserved.

| Row | x | y | z | w | t | s |
| --- | --- | --- | --- | --- | --- | --- |
| a | 1 | ? | 0 | ? | 1 | ? |
| b | 0 | ? | ? | ? | ? | 1 |
| d | ? | 0 | ? | ? | 0 | 1 |
| e | ? | ? | 1 | ? | ? | ? |
| f | 0 | 0 | 0 | 0 | 1 | 0 |

Its regularized target Gram (regularizer one) is

$$
G=\begin{pmatrix}5&2&2&2&1\cr 2&5&1&3&1\cr 2&1&3&1&0\cr 2&3&1&5&0\cr 1&1&0&0&2\end{pmatrix}.
$$

The reference signatures specify the metric, not the desired
labeled output of the solver. There are three different full
realizations with this mask and target.

    >>> from lattice_filtration_equations.projection_examples import *
    >>> ex = positive_example()
    >>> ps,solutions,tests = check(ex)
    >>> len(solutions), tests
    (3, 32768)
    >>> ps[2].status, ps[3].status
    ('stalled', 'stalled')
    >>> ('a','s') in ps[2].known_after, ('e','s') in ps[2].known_after
    (False, False)
    >>> ps[3].known_after['a','s'], ps[3].known_after['e','s']
    (1, 1)

The human-readable derivation is as follows. In z the weighted
relation forces b=1,d=0; in t it forces b=1,e=0. The overlap
of B and D has target one, already contributed by s where b=d=1.
Hence b*d=0 at w. This fact does not specify either individual bit.

At y, observed d=f=0 gives a+b=e, hence a*b=0.
At w, f=0 and b*d=0 imply a*b=0: a=b=1 would require
d=e=1, contradicting b*d=0. The input pair cannot overlap at
x or z because b(x)=0 and a(z)=0. Thus the only possible
overlap locations for A,B are t,s; t already contributes one.
Since the target overlap is two, a(s)b(s)=1. Consequently a(s)=1.
With b(s)=d(s)=1 and f(s)=0, the weighted relation forces e(s)=1.

This is a strict positive-incidence gain over XX, not merely
a negative-bit exclusion.

    >>> p = ps[3]
    >>> step = next(s for s in p.steps if ('a','s',1) in s.inference.forced)
    >>> step.inference.projection.pair, step.inference.bounds
    (('a', 'b'), (1, 2))
    >>> step.inference.projection.exclusions
    ('x', 'y', 'z', 'w')
    >>> step.labels
    ('projected-region-difference',)
    >>> p.result is None
    True

## 3. Category formula and provenance

The projected possible-one class is the explicit universe
minus the excluded product region. Re-root these classes at
a, then subtract its prior observed domain K:

    (U-Z)-K

where U denotes the universe star and Z the named projected
product-exclusion star. This constructs a new positive edge
a(s) without reading the hidden reference output incidence.
The next kernel step uses the existing product-augmented
signature-cell construction. Both append actual category
terms and restore the original exposed interfaces.

    >>> from lattice_filtration_equations.graph_completion import _edges
    >>> _edges(step.stars[0][1]) == frozenset({('a','s')})
    True
    >>> step.result.sources==ex.observation.term.sources and step.result.sinks==ex.observation.term.sinks
    True
    >>> all(a['a','s']==a['e','s']==1 for a in solutions)
    True

Each projected inference stores its pair, target, prior and
projected domains, relation indices, support labels, prior
observed bits and product facts, complete local choice sets
and examined-pattern counts (or a skipped marker). The
schedule verifier recomputes this evidence, then compares
actual category stars, repaired append, frozen edges, operator
and both interfaces. The independent small global oracle
enumerates all assignments directly against the Gram, checking
every inferred bit and retained product even for stalled prefixes.
It is not used to select category expressions.

## 4. Controls

The four matched modes are off, bits, relational (XX) and
projected. They share the same kernel pool, cap and diagonal
settings. Additional projection enumeration is counted separately
from ordinary kernel-pattern tests, pair scans and formula cells.
A per-support cap is not a wall-time or overall work cap. The
positive example uses cap 256 and its independent full-Gram
control uses 32768 global assignments; cap one is also tested.
The previous seven XX controls are retained.

    >>> ex = batch()[1]
    >>> ps,solutions,tests = check(ex)
    >>> ps[-1].status, len(solutions)
    ('stalled', 3)
    >>> ex = next(e for e in batch() if e.name=='overlap-conflict')
    >>> ps,solutions,tests = check(ex)
    >>> ps[-1].status, len(solutions)
    ('infeasible', 0)

The regression checks all 243 ternary masks of a single weighted
support against independent Boolean enumeration, with and without
a retained product constraint; it also checks 243 two-row
mask/Gram combinations against the full oracle. No global
minimality, completeness, time or memory improvement is claimed.

Lean proves the two weighted product exclusions, positive suffix
and projected-region frozen-edge identity. The mathematical
projection soundness argument is above; the finite enumerator,
scheduler and Python correspondence are not formalized.
Run python -m lattice_filtration_equations.projection_examples
to reproduce the derivations, evidence, raw and repaired terms,
work counters and independent full-Gram counts.

## 5. Verified measurements and limitations

[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46918621301)
passed both Python versions (161 unit tests, 825 doctests, all
executable collections and dependency audits) and all six Lean
modules on the first attempt for the revised source head.
PR #38 merged only after that success. The initial head's positive
suffix Lean proof failed on simp recursion; a direct proof from
product-one and exact Boolean arithmetic corrected it. The parallel
first-head push encountered HTTP 403 at toolchain installation.

The positive example has three full-Gram realizations, verified by
32768 independent assignments. Both Python jobs reproduced:

| Mode | Known bits | Retained products | Kernel patterns | Projection patterns | Diagonal checks | Pair scans | Formula cells |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Off | 19 | 0 | 74 | 0 | 5 | 0 | 2 |
| Bits | 19 | 0 | 74 | 0 | 5 | 10 | 2 |
| Relational | 19 | 1 | 108 | 0 | 10 | 15 | 2 |
| Projected | 21 | 6 | 236 | 796 | 25 | 25 | 4 |
| Cap-one off | 15 | 0 | 0 | 0 | 5 | 0 | 0 |
| Cap-one bits | 17 | 0 | 1 | 0 | 15 | 27 | 1 |
| Cap-one relational | 17 | 4 | 1 | 0 | 20 | 32 | 1 |
| Cap-one projected | 17 | 4 | 1 | 10 | 20 | 32 | 1 |

All modes remain stalled; no completed tree cost is reported.
The additional two positive bits are certified and hold in every
full realization. The cap-one projection has no extra bit or
product gain over relational mode.

The previous XX controls remain valid. The disjoint and both-full
completed expression costs remain 33 and 49. The maximal-overlap
completed graph is unchanged but projected synthesis increases
tree cost from 34 to 41: the generic region difference does not
reuse the simpler known-partner formula. This is a genuine
expression-cost regression, not a semantic failure. The projected
mode is opt-in. The intermediate case remains ambiguous, the
conflicting overlap is rejected, and the previous collective case
still knows 15 bits with seven products despite 757 additional
projection patterns. Its cap-one control knows 14 bits with eleven
products and adds 19 projection patterns without an inference gain.
Both-full adds two projection patterns without improvement.

No timing, memory or general completeness claim follows. Per-pair
projection repeats some local support enumeration; caching and
joint overlap forms are possible research directions, not implemented
optimizations. Joint linear forms of products may preserve
correlations lost by separate pair projections. The next increment
should test this on independently specified metrics and compare
actual category expressions as well as deduction strength.

**Python example source:** [`projection_examples.py`](../src/lattice_filtration_equations/projection_examples.py)
