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
The new code and proofs require exact-head CI before merge.
