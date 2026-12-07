# XVIII. Signed relations as category-equation formulas

The previous increment chose between certified geometric premises by
the cost of the category expression they produced. But the competing
premises a-b=d and c+e=d were equal in geometric support and length;
the first was disadvantaged because the existing synthesis language
expanded a generic signature cell. Here the algebra itself gains new
constructions without changing its original operators.

## Nested difference and nonunit weights

Let a,b,d be binary incidences at a single destination. For a nonzero
integer k the relation

$$
k(a-b-d)=0
$$

is equivalent to a=b+d. It admits a binary d exactly when b is at
most a, and the unique value is a AND NOT b. Therefore for known
neighborhoods B contained in A, re-root A and B at the missing row
and use the actual category formula X-Y. The scaling is canceled
in integer arithmetic, never in the category algebra.

Subtraction removes exposed ports as well as frozen edges. Thus
X-Y need not be contextually equal to the canonical star for the
difference. Append it to the partial term and repair the exposed
sinks and sources with the existing edge-free boundary operations.
Only then compare with the independently decoded completed term.

    >>> from lattice_filtration_equations.formula_examples import *
    >>> old,new,control = compare_signed(signed_examples()[0])
    >>> new.status, new.steps[0].inferred
    ('unique', (('d', ('x', 'y')),))
    >>> context_equal(new.result,control.result)
    True
    >>> expression_cost(new.result)<expression_cost(old.result)
    True
    >>> new.result.sinks==new.original.sinks and new.result.sources==new.original.sources
    True

If B is not contained in A, the expression X-Y exists but does not
solve the arithmetic premise. The invalid-nesting control must return
a replayable contradiction, not an equation inferred from a plausible
set operation.

    >>> old,new,control = compare_signed(signed_examples()[3])
    >>> new.status, new.verify_conflict(), new.result is None
    ('infeasible', True, True)

## Complement and signed residual

A relation k(a+d)=k at every column forces D to be the complement of
A in the declared finite destination universe U. The actual category
formula is U-X, not a global complement operation. If instead

$$
d=a+r,quad r\in\lbrace-1,0,1\rbrace,
$$

the positive residual class must be disjoint from A, and the negative
class must be contained in A. With the named residual classes P and N
the category formula is (X+P)-N. These classes are supplied independent
premises, not inferred output labels. Scaled residuals use the same
integer cancellation. The executable examples show the typed pullback
including the nonzero residual metric.

    >>> for ex in signed_examples()[1:3]:
    ...     old,new,control = compare_signed(ex)
    ...     print(new.status, new.verify(), relation_block(new).is_isometric_embedding)
    unique True True
    unique True True

## A bounded grammar of known stars

For a fixed output row, represent each known re-rooted star by a mask
of its frozen incidences on the finite declared frame. Use known stars,
the explicit universe, the empty star and named residual classes as
leaves. The grammar uses category addition and subtraction only.
Their edge masks are union and difference. The target mask is obtained
by independent arithmetic decoding of the premise on observed bits,
not by constructing C directly from the missing row.

Keep one least tree-cost expression per mask, with deterministic
ties; try signed templates first, then two rounds of ordered binary
compositions over a snapshot of at most 64 retained masks per output.
Count every examined pair (two operators). This is a bounded grammar,
not a complete minimal expression search. A mask equivalence is only
about frozen edges in this restricted grammar; it is not contextual
equality, not valid for arbitrary multiplication, and may forget
different exposed interfaces. We retain a proposed group of stars only
if the actual repaired appended expression is cheaper than the legacy
construction. The independent step replay checks all edges, connector,
provenance and both boundaries. This policy may miss better repairs
because it keeps only one representative per mask. No change to
default synthesis or the upstream algebra is made.

A nonunit relation 2d=a+b-c is a useful test. Under its binary
feasibility premise d=1 precisely if a=b=1 and c=0. Correlated
observed signatures may allow a simpler expression than the universal
three-input formula. Neither a generic signature cell nor a cheaper
formula can change the decoded bits.

    >>> old,new,control = compare_signed(signed_examples()[4])
    >>> new.steps[0].inferred
    (('d', ('x',)),)

A general signed sum cannot be treated as category union and
subtraction. For a=b=c=1, a+b-c=1 but the category membership of
(A+B)-C is zero. This is why every formula has explicit binary
premises and independent arithmetic replay.

## Geometry selects premises; algebra selects constructions

    >>> ex = competing_formulas()
    >>> old,new = compare_gram(ex)
    >>> old.status, new.status, context_equal(old.result,new.result)
    ('verified', 'verified', True)
    >>> metrics(new)[-1]<metrics(old)[-1]
    True
    >>> new.deduction.pattern_tests==old.deduction.pattern_tests
    True

Use the identical fixed kernel pool, radius, combination limit, local
width and premise order; enable compact synthesis separately. The
ten XVII controls are rerun, including the permuted adder, cycle,
four-input composition and inconsistent and genuinely stalled cases.
Full Gram comparison and typed inclusion on an independent kernel
basis remain mandatory. The formula pair counter excludes arithmetic
target-mask decoding, formula construction, verification and runtime;
pattern counts retain their previous meaning. No performance claim.

The cycle also tests bounded complete-proof lookahead: run at most
eight fixed-order proofs, moving a different certified premise to the
front each time and retaining all original constraints. Select the
least final repaired expression, with the original fixed order among
the choices. This is a small rollout control, not a globally optimal
scheduler or an equal-runtime-budget comparison. Count all attempted
orders and all their pattern and formula pair work, compare against
fixed and adaptive single runs. It cannot be worse than the fixed
control on the measured final cost by construction, but the additional
search may not buy any improvement.

    >>> fixed,greedy,best,branches = cycle_rollouts()
    >>> len(branches), best.verify()
    (8, True)
    >>> expression_cost(best.result)<=expression_cost(fixed.result)
    True

Run python -m lattice_filtration_equations.formula_examples for the
full derivations and counts. Lean states the Boolean signed-difference
necessity and sufficiency, re-rooted frozen-edge identity and repaired
contextual equality with explicit complete-edge premise, complement
and signed residual implications. The Python search and its cost
heuristic are not formalized. Partial observation masks remain open.
## Observed results and a human-readable cyclic proof

[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46907531636)
passed on both Python versions (144 unit tests, 739 doctests, all
examples and audits) and all six Lean modules on attempt 1. PR #32
merged only after that success. Both Python jobs reported these
measurements for the explicit signed premises.

| Example | Binary patterns old/new | Formula pairs new | Repaired tree cost old/new |
| --- | --- | --- | --- |
| Scaled nested difference | 8/8 | 32 | 54/40 |
| Complement | 8/8 | 32 | 33/33 |
| Signed residual update | 8/8 | 274 | 51/34 |
| Invalid nesting | 4/4 | 0 | No graph |
| Nonunit intersection | 8/8 | 169 | 66/40 |

With identical fixed premise order, the Gram-kernel controls gave:

| Example | Combinations | Binary patterns old/new | Formula pairs new | Repaired tree cost old/new |
| --- | --- | --- | --- | --- |
| Adder | 56 | 112/112 | 453 | 177/177 |
| Permuted adder | 56 | 112/112 | 453 | 177/177 |
| Cycle | 56 | 90/90 | 267 | 91/44 |
| Four inputs | 56 | 192/192 | 582 | 343/343 |
| Competing formulas | 8 | 8/8 | 32 | 62/48 |

No-kernel and nonempty-kernel stalls, fractional infeasibility and
inconsistent full/known-block Gram statuses remained unchanged.
The full-Gram inconsistency still exposed no result, despite 194
formula-pair probes. The extra synthesis work is real; unchanged
binary pattern counts do not imply unchanged runtime.

For the cycle take observed A=xy, B=yz, C=xz. The fixed pool's first
premise is a-b-c+2f=0; the next two are c-d-f=0 and b-e-f=0.
The first is not simply a linear subtraction in the category algebra.
But the known incidence signatures make f=1 only at z. In this
particular observation frame it is enough to re-root C and A at f
and subtract. The next two deductions use nested differences C-F
and B-F after re-rooting at d and e respectively. The three
category constructions encode elimination, then two set differences.
They are local formulas justified by the observed incidence
relations, not global identities on arbitrary neighborhoods.

    >>> ex = cycle()
    >>> old,new = compare_gram(ex)
    >>> [s.inferred for s in new.deduction.steps]
    [(('f', ('z',)),), (('d', ('x',)),), (('e', ('y',)),)]
    >>> from category_equations import from_operator
    >>> I,O,C = from_operator(ex.term.operator)
    >>> f = C('f')*C('x','z')-C('f')*C('x','y')
    >>> d = C('d')*C('x','z')-C('d')*C('z')
    >>> e = C('e')*C('y','z')-C('e')*C('z')
    >>> all(context_equal(s.stars[0][1],t) for s,t in zip(new.deduction.steps,(f,d,e)))
    True
    >>> expression_cost(new.result), new.deduction.verify()
    (44, True)

The compact stars have total tree cost 25 instead of 72; the final
boundary-repaired expression has cost 44 instead of 91. Recompute the
whole target Gram and independent typed basis as before. No global
minimality claim is made.

More generally, on the finite destination frame identify two columns
when their known-incidence signatures and named residual values agree.
Every grammar expression formed from the permitted leaves by union
and difference is constant on these classes, by induction. A unique
arithmetic decoding is also constant on these classes because its
weighted equations are identical there. An unbounded grammar is
expressive enough to realize the decoded function: intersect each
chosen class of matching literals using differences from the universe,
then union the selected classes. This explains the generic signature
construction and the possibility of much shorter formulas exploiting
relations among the observed signatures. The bounded grammar does
not guarantee the shortest such expression or retain every distinct
boundary representation. This observation is a finite-frame argument,
not a new unrestricted graph rewrite or a formal Lean theorem.

The bounded cycle rollout (eight attempted orders, 600 pattern tests)
did not improve on the single fixed-order proof in either synthesis
mode. Without compact synthesis the fixed/adaptive/rollout final costs
were 91/103/91; with compact synthesis 44/45/44. Compact rollout also
examined 2091 formula pairs. It avoided the adaptive regression only
by retaining the fixed proof as a control, so there is no evidence
here for a better global scheduling policy. No runtime, memory or
general shortest-expression claim is established.

**Python example source:** [`formula_examples.py`](../src/lattice_filtration_equations/formula_examples.py)
