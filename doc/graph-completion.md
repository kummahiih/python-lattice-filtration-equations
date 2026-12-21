# XIV. Deduction of missing category equations

## From a metric constraint to a missing neighborhood

XIII discovered relations in a complete graph. Here the original input
is a partial category term. An independent constraint on the intended
full structure is supplied, not guessed from a small norm of the partial
graph. In the first example, three row stars are known:

    C(a)*C(X,Y) + C(b)*C(Z,W) + C(c)*C(X,Z)

The fourth row d is unknown. The groups X,Y,Z,W are disjoint, each
with m named vertices. The intended regularized Gram is specified by
row counts and pair intersections:

$$
G=\begin{pmatrix}2m+1&0&m&m\cr0&2m+1&m&m\cr m&m&2m+1&0\cr m&m&0&2m+1\end{pmatrix}.
$$

With regularizer 1, the nullspace of G-I is spanned by (1,1,-1,-1).
If the specified Gram is realized as $AA^T+I$, the relation
$A^Tc=0$ follows from $c^T(G-I)c=0$. This is a necessary geometric
constraint, not a promise the target Gram has a binary realization.

For arbitrary known sets A,B,C, the unknown membership is
$a+b-c$ at each column. It is binary exactly when
$A\cap B\subseteq C\subseteq A\cup B$. In that case the unique answer
is the union of $(A\cup B)\setminus C$ and $A\cap B$.
Neither set union alone nor symmetric difference is the integer sum.

Re-root the known row stars at d, calling them P,Q,R. The actual
category expression for the missing star is

    ((P+Q)-R) + (P-(P-Q))

The second summand constructs the intersection using subtraction twice.
These are real category operations; their frozen edges represent the
formula. They do not automatically preserve ports. Add the inferred
star to the original partial term and remove excess exposed ports
using C(S)*O and O*C(T), restoring any missing ones. The selected
completion policy preserves exactly the original exposed interfaces.

    >>> from lattice_filtration_equations.graph_completion import *
    >>> t, rows, cols, g = example()
    >>> gd = complete_from_gram(t,rows,cols,("d",),g)
    >>> gd.status, gd.relations
    ('verified', ((1, 1, -1, -1),))
    >>> d = balanced_deduction(t,rows,cols)
    >>> d.completion.predicted
    (('d', ('y0', 'y1', 'y2', 'w0', 'w1', 'w2')),)
    >>> d.verify(), context_equal(d.result,gd.result)
    (True, True)
    >>> context_equal(t,d.result)
    False
    >>> d.result.sinks==t.sinks, d.result.sources==t.sources
    (True, True)
    >>> framed_gram(d.result,rows,cols)==g
    True
    >>> relation_pullback(d.completion).pullback()==((4,),)
    True

The typed inclusion pulls back the reconstructed frame Gram to the
relation norm, computed independently as the regularizer contribution
plus the squared residual norm. The graph completion itself is not
a rewrite of the partial graph: its edges have changed.

## Simultaneous relations, ambiguity, and nonunit coefficients

For a fixed column, split each integral constraint into known and
unknown coefficients. The unknown binary pattern must solve all
equations at once. For k unknown rows, enumerate the 2**k possible
patterns. Columns are independent under these linear incidence
constraints; the exact count of complete labeled graphs is the
product of the per-column counts. No guessed graph is returned if
any count is zero or the product exceeds one.

    >>> from category_equations import from_operator
    >>> I,O,C = from_operator(lambda a,b: None)
    >>> t = C("a")*C("x","y")+C("b")*C("z")+C("c")*C("y","z")
    >>> rows,cols = tuple("abcde"),tuple("xyz")
    >>> rel = ((1,1,-1,-1,0),(1,0,0,-1,-1))
    >>> r = complete_relations(t,rows,cols,("d","e"),rel)
    >>> r.status, r.predicted, r.column_counts
    ('unique', (('d', ('x',)), ('e', ('y',))), (1, 1, 1))
    >>> r.pattern_tests, r.verify()
    (12, True)
    >>> ambiguous = complete_relations(t,rows,cols,("d","e"),rel[:1])
    >>> ambiguous.status, ambiguous.count, ambiguous.result is None
    ('ambiguous', 8, True)

The second relation (d+e=a in incidence arithmetic) determines the
other missing row. These are not assertions about category addition.
The full Gram can also provide both independent kernel relations.

For the weighted constraint a+b=2d, equality of a and b is necessary
and sufficient for a binary d. A singleton incidence cannot be halved.
If an exact signed residual is independently supplied, it can correct
this obstruction; its squared norm alone cannot locate or sign it.

    >>> t = C("a")*C("x")
    >>> rows,cols = ("a","b","d"),("x","y")
    >>> r = complete_relations(t,rows,cols,("d",),((1,1,-2),))
    >>> r.status, r.column_counts
    ('infeasible', (0, 1))
    >>> r = complete_relations(t,rows,cols,("d",),((1,1,-2),),residuals=((1,0),))
    >>> r.status, r.predicted
    ('unique', (('d', ()),))
    >>> relation_pullback(r).pullback()==((7,),)
    True

An explicitly declared frame retains empty rows and columns, unlike the
ordinary edge-derived embedding. Frame labels must be ordinary; literal
I/O at exposed ports are preserved, and other residual graph edges
are unchanged. Unknown rows cannot contain already observed outgoing
edges. A pattern budget bounds the per-column enumeration.

The solver allows 256 patterns per column by default. Replay through
`verify` or `relation_pullback` allows 4096. For wider problems, pass
the chosen limit to each call. If the limit is too small, `verify`
returns false and `relation_pullback` raises `PatternBudgetExceeded`.
An inconsistent record still fails even with enough budget. In the
next example all 13 bits must vanish because they sum to zero. The
solver and replay each check 8192 patterns to establish uniqueness.

    >>> wide = tuple(range(13))
    >>> limit = 2**len(wide)
    >>> record = complete_relations(C(), wide, ("x",), wide, ((1,)*13,), max_patterns=limit)
    >>> record.verify(), record.verify(max_patterns=limit)
    (False, True)
    >>> relation_pullback(record, max_patterns=limit).pullback()
    ((Fraction(13, 1),),)

## What geometry can and cannot determine

The Gram alone does not generally identify named columns. When its
unregularized kernel determines all missing rows, a unique binary
candidate can be checked against the full Gram. If the known principal
block is wrong, reject it. A fractional/nonbinary candidate is
infeasible. A candidate satisfying the kernel is only accepted as a
Gram solution after recomputation of every entry.

    >>> t = C("a")*C("x","y")
    >>> gd = complete_from_gram(t,("a","d"),("x","y"),("d",),((3,1),(1,2)))
    >>> gd.status, gd.completion.count, gd.result is None
    ('underdetermined_by_kernel', 4, True)

Here the full Gram actually allows two labeled solutions, not four.
A positive definite unregularized Gram has no kernel information;
some such targets have no binary realization at all. The kernel
status is deliberately inconclusive about full-Gram feasibility.

## Controls and scope

With m=3, the one-row example examines 24 per-column binary patterns
instead of 4096 whole-frame binary assignments; the two-row,
three-column example examines 12 rather than 64 assignments.
These are exact combinatorial counts, not measured speedups.
The specialized algebraic formula and direct integer solver are
independent constructions with contextual equality of their completed
outputs. Exhaustive small-frame global enumeration is a regression
control. Ordinary saturation, intersection and upstream simplification
preserve edges, so they cannot perform this completion task; their
XIII comparison is retained rather than assigning meaningless costs
to different graph semantics. No general full-Gram realization,
canonical filtration or symbolic inequality solver is claimed.
Run python -m lattice_filtration_equations.graph_completion.


## Binary deduction can be stronger than real linear deduction

Write H=G-rI and suppose H is positive semidefinite. Let n be the
number of rows, k the number of known rows, u=n-k the number of
unknown rows, R=rank H and S the rank of the known principal block.
For a realization H=AA^T, S is the dimension of the span of the
known rows. The kernel of H has dimension n-R. Its subspace with
zero unknown coordinates consists exactly of the relations on the
known rows, of dimension k-S: for a vector supported on the known
rows, zero quadratic form in a positive semidefinite H implies
membership in its kernel. Thus the matrix of kernel constraints
restricted to unknown coefficients has rank

$$
(n-R)-(k-S)=u-(R-S).
$$

It has full column rank exactly when S=R. In that case the kernel
constraints uniquely determine the missing real row coordinates
if consistent; the binary and full-Gram checks still apply.
This is a sufficient criterion for binary uniqueness, not a
necessary one.

Take a+b=d+2e at each binary column. The binary digit of a+b is d,
and its carry is e. There is exactly one binary pair for each
right-hand side 0,1,2. Hence d is symmetric difference and e
intersection. With the original category operations, re-root
A and B at d as P,Q, and at e as U,V. The missing stars are

    (P-Q)+(Q-P)
    U-(U-V)

Their union is added to the observed graph, then the original
exposed interfaces are restored. The relation is linear over the
coefficient lattice but its solution on binary incidence is
nonlinear: intersection and exclusive membership.

    >>> t,rows,cols,g = carry_example()
    >>> gd = complete_from_gram(t,rows,cols,rows[2:],g)
    >>> gd.status, gd.relations
    ('verified', ((1, 1, -1, -2),))
    >>> gd.ranks, gd.known_spans
    ((2, 3, 1), False)
    >>> carry = carry_deduction(t,rows,cols)
    >>> carry.completion.predicted, carry.completion.column_counts
    ((('d', ('x', 'y')), ('e', ('z',))), (1, 1, 1, 1))
    >>> carry.verify(), context_equal(carry.result,gd.result)
    (True, True)
    >>> relation_pullback(carry.completion).pullback()==((7,),)
    True

The four named columns realize all four known bit signatures, including
an explicitly absent column w. The known rows span only a
two-dimensional part of the three-dimensional row space; one equation
in two unknown real bits does not determine a real solution. Yet
binary arithmetic uniquely determines both missing neighborhoods.

There is also a negative control: adding the outer product of
(0,0,2,-1) to H preserves its kernel and known principal block but
changes the target Gram. The unique kernel solution then fails the
full-Gram check. This demonstrates why rank-deficient kernel recovery
must not silently stand in for full Gram verification.

    >>> wrong = ((3,1,1,1),(1,3,1,1),(1,1,7,-2),(1,1,-2,3))
    >>> bad = complete_from_gram(t,rows,cols,rows[2:],wrong)
    >>> bad.status, bad.completion.count, bad.result is None
    ('inconsistent_gram', 1, True)

The rank identity is justified above and independently checked by
exact matrix ranks in Python. Lean formalizes the finite binary carry
identity, not this general rank theorem.

**Python example source:** [`graph_completion.py`](../src/lattice_filtration_equations/graph_completion.py)
