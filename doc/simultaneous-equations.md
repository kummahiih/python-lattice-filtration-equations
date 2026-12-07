# XXVII. Simultaneous category equations: greatest and maximal solutions

Use the finite typed hom lattices with separate formal zeros from
[XXV](hom-enrichment.md) and their explicit residuals from
[XXVI](residuation.md). All products are original balanced category
products, composed in execution order; formal zero is the added
absorbing morphism, not literal O or the ordinary empty term C().
An inequality is contextual refinement in a single typed hom, not
an assertion of typed linear-map equality or geometric isometry.

## 1. Independent unknowns and intersecting residuals

Let the unknowns be x_i : A_i -> B_i with specified intervals
l_i <= x_i <= u_i in the lifted homs. Allow finitely many constraints
of the form a*x_i <= h, x_i*b <= k, or x_i*x_j <= h with distinct
i,j and all displayed products well typed. Fixed/fixed constraints
may also be supplied. The interval defaults are formal zero and
the ordinary top. No repeated occurrence in a product, variable
right-hand bound, or equality constraint is included in this solver.

For constraints with one unknown, XXVI replaces a*x_i <= h by
x_i <= R(a,h), and x_i*b <= k by x_i <= L(b,k).
Intersect those residuals and the original upper bound to obtain
the effective cap c_i. Meets of ordinary arrows are realized by
the original a-(a-b) construction; meeting a formal zero gives
formal zero. Keep the individual residual plans, including missing
constant bits and blocked input bits, as a certificate of each cap.

If there are no coupled products, the system is feasible exactly
when each l_i <= c_i and every fixed/fixed constraint holds.
In that case (c_i) is the greatest solution; no choice of update
order or enumeration of terms is necessary. A formal-zero cap is
a real obstruction to any specified ordinary lower bound.

    >>> from lattice_filtration_equations.simultaneous_equations_examples import unary_example
    >>> sys,r,a,b,i = unary_example()
    >>> r.feasible and r.greatest==(i,)
    True
    >>> len(r.restrictions)
    2
    >>> a.then(i)==a and i.then(b)==b
    True

In the singleton endomorphism hom of C(I), take a=O*C(x),
b=C(x)*O. The two inequalities a*y <= a and y*b <= b
allow respectively the optional right x or left x boundary,
together with passage; their intersection is C(I). The two
original equations happen to be exact at this greatest choice.
In general an upper inequality alone need not attain equality.

## 2. Coupled products: an exact greatest-solution criterion

The feasible assignments above a fixed lower tuple l form a
down-set relative to the product interval: reducing coordinates
toward l preserves every product inequality by monotonicity.
Thus feasibility of the entire system is equivalent to feasibility
of l. This includes fixed products and every interval condition.

Assume l is feasible. Define P_i by intersecting c_i with each
residual obtained by holding the *other* unknown at its lower
bound, in every coupled constraint involving x_i. For example
x_i*x_j <= h adds L(l_j,h) to P_i and R(l_i,h) to P_j.
Then:

**Theorem.** P_i is the greatest attainable value of coordinate i
among all simultaneous solutions. The tuple P is a greatest solution
iff P itself satisfies all the constraints.

Proof: a feasible x satisfies l_j <= x_j, so replacing x_j by l_j
can only decrease a product. The residual adjunction gives
x_i <= each of the residual caps defining P_i. Also l_i <= P_i,
since l is feasible. The assignment obtained from l by replacing
coordinate i alone with P_i satisfies all constraints: those
involving i follow from the residual adjunction, and the others
are unchanged. Hence P_i is attainable. If P is feasible it
dominates all solutions; conversely a greatest solution would
have to dominate every individually attainable P_i, and could not
exceed them. This proves both directions, including systems with
many unknowns, many constraints on a pair, and different hom types.

With default formal-zero lower bounds, coupled products alone
never reduce individual projections: their other factor can be
formal zero. This does NOT imply that the tuple of ordinary tops
is feasible. The distinction between marginal and simultaneous
possibility is essential.

## 3. One increasing sweep gives a maximal, not greatest, solution

Starting at a feasible assignment, fix an ordering of the distinct
variables. At its turn replace x_i by the intersection of c_i
and every residual computed at the *current* other coordinates.
This is the greatest value compatible with all the other values.
The old x_i is compatible, hence the update is increasing, and
the updated tuple is feasible.

**Theorem.** One full sweep yields a maximal solution in the
componentwise order. Later updates only increase the other
coordinates, so the greatest compatible value of an earlier
coordinate can only decrease (residuation is antitone in the
fixed factor). But the earlier chosen value is still feasible,
so it remains greatest compatible. At the end every coordinate
is maximal with the others held fixed. If a distinct larger
feasible tuple existed, increasing only one differing coordinate
would be feasible by monotonicity, a contradiction.

This theorem is specific to upper inequalities with distinct
unknowns in each product. It is not a convergence assertion for
general nonlinear equation solving or simultaneous decreasing
updates starting at an infeasible top.

A minimal obstruction uses **no ordinary labels**. In the
endomorphism hom of C(I) in the empty frame, the ordinary arrows
are z=C() and i=C(I). Require both unknowns to be ordinary
(by lower bound z), and x*y <= z. Their flags compose by
conjunction. Both individual projections are i, but i*i=i is
not below z. The two maximal solutions (i,z) and (z,i) are
incomparable. They are produced by opposite sweep orders.
This failure is not caused by lattice geometry, graph size, or
an imperfect search heuristic.

    >>> from lattice_filtration_equations.simultaneous_equations_examples import empty_obstruction
    >>> sys,r,first,second = empty_obstruction()
    >>> r.feasible and r.greatest is None
    True
    >>> first!=second and sys.feasible(first) and sys.feasible(second)
    True
    >>> sys.feasible(r.projections)
    False
    >>> first==sys.maximize(order=(0,1))
    True

The three-variable triangle with each pair product below z has
three maximal solutions, one with each possible passing coordinate.
A single sweep returns one, not a list of all maximal solutions.

## 4. Compile coupled products into conflicts and covers

Each lifted hom is itself an ideal lattice: add a new minimum
generator PRESENT below all the optional generators of XXV.
The empty ideal represents formal zero; a nonempty ideal contains
PRESENT and represents an ordinary arrow, with PRESENT alone
representing the ordinary least arrow. The principal generator
of an optional bit includes all its prerequisites and PRESENT.
For an arrow cap, retain all generators below it.

Let g_k and h_l be these principal arrows in the two operand
homs. Compute their actual typed products g_k*h_l. For a proposed
upper bound b, declare a pair (k,l) a conflict if its product is
not below b, recording the forbidden output bits. Include PRESENT
among output bits of ordinary products, so a formal-zero bound
cannot accidentally accept an ordinary C() product.

**Theorem.** For any ideals X,Y beneath the caps, x*y <= b iff
there is no conflict in X times Y. Moreover x*y=b iff no conflict
is present and each output bit of b (including PRESENT when
ordinary) has a supporting pair in X times Y.

Proof: the quantaloid composition preserves arbitrary joins,
including empty joins. Each arrow is the join of all the
principal generators in its ideal. Therefore x*y is exactly
the join of the principal pair products; a join lies below b iff
every summand does. Equality is then precisely coverage of all
bits of b. For formal zero there are no required output bits,
and any selected ordinary pair would conflict. This handles
both the empty and nonempty ideal cases without conflating them.

The compiler evaluates the actual category products rather than
assuming that an edge can be independently added while ignoring
boundaries. It reports conflict pairs and their forbidden output
bits, plus a disjunction of supporting pairs for every required
output bit. It does not claim that enumerating all maximal
conflict-free ideals or minimum-cost exact covers is efficient.

## 5. A two-label rectangle obstruction

In End(C(I)) on labels a,b, constrain ordinary x below
O*C(a,b) and ordinary y below C(a,b)*O. Their product has
no exposed boundaries or passage and its frozen edges are exactly
the rectangle T_x times S_y. Let the bound have only the two
diagonal edges (a,a),(b,b), with both exposed boundaries empty.
The cap states and bound are realized by actual C,+,*,-,O
expressions, including the usual boundary repair.

The compiler finds precisely two conflicts:
choosing right a in x with left b in y generates forbidden
edge (a,b), and choosing right b with left a generates (b,a).
Each diagonal edge has one supporting pair.

    >>> from lattice_filtration_equations.simultaneous_equations_examples import rectangle_example
    >>> sys,r,plan = rectangle_example()
    >>> r.feasible and r.greatest is None
    True
    >>> len(plan.conflicts)
    2
    >>> {m for _,_,m in plan.conflicts}=={frozenset({("edge","a","b")}),frozenset({("edge","b","a")})}
    True

There are nine feasible pairs among the sixteen ordinary candidate
pairs. The four maximal pairs, expressed by their selected
right/left boundary sets, are

    ({a,b},empty), (empty,{a,b}), ({a},{a}), ({b},{b}).

There is **no exact solution**: producing both diagonal edges
would require selecting both rows and both columns, creating
both forbidden off-diagonal edges. Each individual diagonal
cover exists, but they cannot be realized simultaneously.
The two opposite sweeps from the least assignment give the
first two maximal pairs; starting with the feasible a-diagonal
pair gives the third. The fourth is obtained dually by seeding
the b-diagonal. This explicitly demonstrates the dependence
on feasible seed as well as coordinate order, and why maximal
inequality solutions are not necessarily exact.

## 6. Verification and limits

Run python -m lattice_filtration_equations.simultaneous_equations_examples.
The singleton control constructs a complete product table using actual
upstream terms, obtains the typed homs by fixed-point equations,
and compares the projection criterion and two sweep orders with
independent exhaustive pair enumeration. It repeats the criterion
for ordinary least lower bounds, which can make a system infeasible.
Further regression controls use actual mixed fixed-factor systems,
the empty-frame triangle, the two-label rectangle, and compare the
principal conflict/cover test against every pair of actual singleton
endomorphisms for ordinary and formal-zero bounds.

Independent Boolean-state model predictions (not CI results yet):

| Control | Count |
| --- | ---: |
| Typed bound queries | 9338 |
| Candidate pairs | 159902 |
| Feasible pairs | 103329 |
| Greatest-solution queries | 3087 |
| Multiple-maxima queries | 6251 |
| Queries with an exact factorization | 8082 |
| Opposite sweep orders differ | 6251 |
| Total maximal pairs | 17080 |
| Ordinary-only infeasible queries | 3240 |
| Ordinary-only greatest queries | 4981 |
| Ordinary-only maximal pairs | 7280 |

These are exact finite counts, not runtime or memory measurements.
No optimization claim is made. The general theorems use the
finite lifted homs and actual product monotonicity; no geometry
or typed linear maps are needed. Repeated-variable products,
variable upper targets, general simultaneous equalities and
globally minimal expressions require additional mathematics.
The Lean slice proves typed order/monotonicity and projection
principles; the full finite-system solver, cover compiler and
Python correspondence are not formalized.

**Python example source:** [`simultaneous_equations_examples.py`](../src/lattice_filtration_equations/simultaneous_equations_examples.py)
