# Worked examples: reading lattices as equations

The aim is twofold: find a symbolic description that a human can inspect
and manipulate, and test whether automated rewriting finds useful forms.
These examples are executable doctests; the companion unit tests check
the mathematical metadata, actual frozen connections, exposed interfaces,
and solver output. The original category-equations operators are used.

## 1. Read the canonical stages, not just the basis matrix

Let L have an orthogonal integer basis with squared lengths 1,4,4,16.
Write Z for the zero lattice, A for the first axis, B for the first three
axes, L for the full lattice. The canonical filtration is

    Z -> A -> B -> L

    >>> from lattice_filtration_equations import canonical_filtration, filtration_equations, context_equal
    >>> from lattice_filtration_equations.examples import orthogonal_filtration, equal_slope_diamond
    >>> stages, lattices, quotients = orthogonal_filtration()
    >>> [s.rank for s in stages]
    [0, 1, 3, 4]
    >>> [s.det_squared for s in stages]
    [1, 1, 16, 256]
    >>> [(q.rank, q.det_squared) for q in quotients]
    [(1, 1), (2, 16), (1, 16)]
    >>> [a.compare_slope(b) for a,b in zip(quotients, quotients[1:])]
    [-1, -1]
    >>> print(filtration_equations(stages).chain)
    C(L0) * C(L1) * C(L2) * C(L3)

The quotient slopes are respectively $0,\log2,\log4$.
The two equal-length middle axes form a single rank-two semistable block.
A coordinate flag could artificially split it, but the canonical
filtration does not. This is information attached to nodes and quotient
lattices, not encoded in edge connectivity alone.

## 2. See why a filtration is canonical rather than merely a flag

Let P be the span of axes 1,2 and Q the span of axes 1,3.
Both are saturated sublattices between A and B. The two paths refine the
same block, and their successive quotient slopes coincide.

    >>> e = equal_slope_diamond()
    >>> A, P, Q, B = (e.nodes[k] for k in ("A","P","Q","B"))
    >>> [(P.quotient(A).rank,P.quotient(A).det_squared),
    ...  (B.quotient(P).rank,B.quotient(P).det_squared)]
    [(1, 4), (1, 4)]
    >>> Q.quotient(A).compare_slope(B.quotient(Q))
    0

Instead of listing each path and the direct inclusion separately,

    C(A)*C(P)*C(B) + C(A)*C(Q)*C(B) + C(A)*C(B)

write the optional refinement as one equation:

    C(A) * (C(P,Q) + I) * C(B)

    >>> print(e.expanded)
    (C(A) * C(P) * C(B) + C(A) * C(Q) * C(B)) + C(A) * C(B)
    >>> e.compact == e.C("A")*(e.C("P","Q")+e.I)*e.C("B")
    True
    >>> context_equal(e.expanded,e.compact)
    True
    >>> sorted((op.source,op.sink) for op in e.compact.operations)
    [('A', 'B'), ('A', 'P'), ('A', 'Q'), ('P', 'B'), ('Q', 'B')]
    >>> e.verify()
    True

The inclusion A -> B is the bypass. The intermediate branches are
alternative refinements, not additional canonical stages. Neither C(P,Q)
nor + means the sum of the sublattices P and Q. Likewise I is the upstream
identity term, not a quotient lattice or a claim that two distinct
lattices are identical. The equality concerns declared inclusion edges
and both exposed interfaces, not an enumeration of all possible paths.

## 3. Use O and subtraction to manipulate the diagram's interface

The lattice B can be retained as a vertex while no longer exposed as
an output. Multiplication by O performs exactly that operation.

    >>> from lattice_filtration_equations.examples import terminated_diamond, subtract_shortcut
    >>> t = terminated_diamond()
    >>> t.compact.sinks, t.compact.sources
    ({'A'}, set())
    >>> len(t.compact.operations)
    5
    >>> t.verify()
    True

To remove the direct inclusion from the *diagram*, not from the
mathematical partial order, subtract C(A)*C(B). But subtraction removes
exposed ports too. Restore the boundary with C(A)*O + O*C(B):

    (C(A)*(C(P,Q)+I)*C(B) - C(A)*C(B)) + C(A)*O + O*C(B)
    = C(A)*C(P,Q)*C(B)

    >>> s = subtract_shortcut()

The order of atoms inside C is not part of its semantics. The executable
test checks the actual equation independently of display order.

    >>> s.compact == s.C("A")*s.C("P","Q")*s.C("B")
    True
    >>> context_equal(s.expanded,s.compact)
    True
    >>> sorted((op.source,op.sink) for op in s.compact.operations)
    [('A', 'P'), ('A', 'Q'), ('P', 'B'), ('Q', 'B')]
    >>> s.compact.sinks, s.compact.sources
    ({'A'}, {'B'})

The underlying inclusion A subset B remains true. The diagram no longer
declares that shortcut. This distinction matters for reasoning about
cover edges versus explicit transitive inclusions.

## 4. A non-coordinate short direction

Take $`G=\begin{pmatrix}5&6\cr 6&8\end{pmatrix}`$, a rank-two Euclidean lattice in its given integer
basis. Neither supplied basis vector is shortest. Gauss reduction finds
$u=(1,-1)$. The canonical rank-one stage is $\mathbb Z u$.

    >>> f = canonical_filtration([[5,6],[6,8]])
    >>> f[1].basis
    ((1, -1),)
    >>> [s.det_squared for s in f]
    [1, 1, 4]
    >>> [str(s.quotient_det_squared) for s in f[1:]]
    ['1', '4']

The quotient is an orthogonal projection with squared covolume 4, not
a quotient of the basis matrix by entrywise subtraction.

Contrast $`G=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$, whose canonical filtration has no
intermediate stage:

    >>> [s.rank for s in canonical_filtration([[2,1],[1,2]])]
    [0, 2]

The shape of the equation reflects the geometric distinction. The
calculus displays the stage discovered by arithmetic; it does not
replace shortest-vector discovery.

## 5. A rank-four lattice with hidden orthogonal blocks

Now consider two sheared blocks with Gram matrices $`\begin{pmatrix}5&6\cr 6&8\end{pmatrix}`$
and four times that matrix. In each block, columns (1,-1),(2,-1)
give a unimodular change of basis. In the new basis the combined
Gram is diagonal with squared lengths 1,4,4,16.

    >>> from lattice_filtration_equations.examples import sheared_blocks
    >>> g, basis, diagonal, stages, coordinates = sheared_blocks()
    >>> diagonal
    ((1, 0, 0, 0), (0, 4, 0, 0), (0, 0, 4, 0), (0, 0, 0, 16))
    >>> [s.rank for s in stages]
    [0, 1, 3, 4]
    >>> coordinates[1]
    ((1, -1, 0, 0),)
    >>> coordinates[2]
    ((1, -1, 0, 0), (2, -1, 0, 0), (0, 0, 1, -1))

The middle block merges equal slopes from two *different* summands.
The graph equation is again C(Z)*C(A)*C(B)*C(L), yet the coefficient
vectors in the original basis now look quite different. This is an
example of how the symbolic diagram can isolate the invariant shape
from the chosen coordinates. The explicitly supplied change of basis
is checked; general rank-four reduction is not implemented.

An equal chain does not imply equal Euclidean lattices:

    >>> _, _, q1 = orthogonal_filtration((1,4,4,16))
    >>> _, _, q2 = orthogonal_filtration((1,9,9,25))
    >>> [q.rank for q in q1] == [q.rank for q in q2]
    True
    >>> [q.det_squared for q in q1] == [q.det_squared for q in q2]
    False

The diagram and geometric data must travel together.

## 6. Lattice geometry as a guide to simplifying an inclusion diagram

In an orthogonal rank-eight ambient lattice, take a and b to be the
first and second coordinate lines. Six common superspaces are spanned
by axes 1,2,k for k=3,...,8. There is also one private superspace per
line: $u=\mathrm{span}(1,3)$, $v=\mathrm{span}(2,4)$. Every listed edge is an actual strict
inclusion, though not necessarily a cover or a canonical-filtration edge.

    C(a)*C(3,4,5,6,7,8,u) + C(b)*C(3,4,5,6,7,8,v)

The geometry of the *row-neighborhood embedding* detects the shared
pattern. This auxiliary lattice is not the rank-eight ambient lattice.

    >>> from lattice_filtration_equations import lattice_candidates
    >>> from lattice_filtration_equations.examples import inclusion_fan, compare_modes
    >>> fan = inclusion_fan()
    >>> proposal, = lattice_candidates(fan.expanded)
    >>> proposal.gram
    ((8, 6), (6, 8))
    >>> proposal.filtration[1].basis
    ((1, -1),)
    >>> proposal.filtration[1].det_squared
    4
    >>> context_equal(proposal.expression,fan.compact)
    True
    >>> fan.check_inclusions(proposal.expression)
    True

The human-readable form is:

    C(a,b)*C(3,4,5,6,7,8) + C(a)*C(u) + C(b)*C(v)

The distinction between shared and exceptional relationships is explicit.

## 7. Compare symbolic discovery with hand-written forms

Run:

    python -m lattice_filtration_equations.examples

This prints each expanded and hand-written form, then the extracted form,
cost, cumulative e-node count, proposal count, stopping reason and
elapsed time for plain, intersection and lattice modes at equal
round/node budgets.

    >>> results = compare_modes(fan)
    >>> [mode for mode, _, _ in results]
    ['plain', 'intersection', 'lattice']
    >>> [(mode,r.original_cost,r.cost) for mode,r,_ in results]
    [('plain', 19, 19), ('intersection', 19, 17), ('lattice', 19, 17)]
    >>> all(r.verify() and fan.check_inclusions(r.expression) for _,r,_ in results)
    True

The numbers are structural costs, not performance or readability
measurements. The direct intersection control can already discover
this pairwise pattern. Timing is printed but not asserted in tests.
For human clarity compare the extracted expression to the hand-written
one, retaining the stage and quotient data. A shorter equation is not
necessarily the clearest mathematical explanation.

## Next examples

Continue with [summand interleavings, meet/join and quotient towers](advanced-lattice-examples.md).

General nonorthogonal higher-rank filtrations and a general calculus of
projected quotient maps and compatible decompositions remain research targets. In
particular, distinguish the ambient Euclidean geometry from the auxiliary
graph-neighborhood lattice throughout. Neither the solver nor these
examples establish a general symbolic calculus for lattice quotients.

**Python example source:** [`examples.py`](../src/lattice_filtration_equations/examples.py)
