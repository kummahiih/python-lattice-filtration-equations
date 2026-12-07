# XIII. Category equations discover collective incidence structure

Start with actual category terms, not an externally supplied Gram.
Let X,Y,Z,W be disjoint nonempty groups of m destination labels.
The expanded equation is

    C(a)*C(X,Y) + C(b)*C(Z,W) + C(c)*C(X,Z) + C(d)*C(Y,W)

where C(X,Y) means C applied to the union of the labels. The row
neighborhoods satisfy a balanced signed relation. The Gram of the
actual binary adjacency A is G = AA^T + r I, and for c=(1,1,-1,-1),

$$
c^TGc=\|A^Tc\|^2+r\|c\|^2=4r.
$$

The regularizer is positive, so equality with the regularizer contribution
is equivalent to exact incidence cancellation, not merely a short norm.
Every destination has the same number of positive and negative incident
rows. Thus its nonempty signature is one of four cross pairs or all four
rows. This is a joint structural statement: within these four rows,
a singleton, same-sign pair or triple is impossible.

    >>> from lattice_filtration_equations.graph_relations import *
    >>> from lattice_filtration_equations.embedding import embed_equation
    >>> t = example()
    >>> embed_equation(t).gram
    ((7, 0, 3, 3), (0, 7, 3, 3), (3, 3, 7, 0), (3, 3, 0, 7))
    >>> examined, ds = collective_candidates(t)
    >>> examined, len(ds)
    (3, 1)
    >>> d, = ds
    >>> d.relation.coefficients
    (1, 1, -1, -1)
    >>> d.relation.diagonal, d.relation.cross, d.relation.norm
    (28, -24, 4)
    >>> d.groups
    ((('a', 'c'), ('x0', 'x1', 'x2')), (('a', 'd'), ('y0', 'y1', 'y2')), (('b', 'c'), ('z0', 'z1', 'z2')), (('b', 'd'), ('w0', 'w1', 'w2')))
    >>> d.verify()
    True

The resulting category expression is

    C(a,c)*C(X) + C(a,d)*C(Y) + C(b,c)*C(Z) + C(b,d)*C(W)

Each column belongs to exactly one signature, and its incoming edges
are precisely those of the corresponding star product. This proves
edge preservation independently of the metric. Rows outside the support
remain explicit residual stars. Subtract extra exposed ports using
C(S)*O + O*C(T), then add missing exposed ports by the same construction.
The repair contains no frozen edges. The contextual oracle additionally
checks connector, literal kind and both interfaces.

    >>> t2 = example(boundary=True)
    >>> d2, = collective_candidates(t2)[1]
    >>> context_equal(d2.raw,t2), d2.verify()
    (False, True)

## Negative controls and costs

For m=3, pairwise intersections give four separate proposals, each
factoring only one cross pair. The joint grouping is one proposal;
direct whole-column grouping produces the same result without geometry.
For this family the tree costs are 8m+11 and 4m+15, respectively; the
m=1 case gets no cost reduction. The counts are root candidate counts,
not full saturation search counts. No speed improvement is claimed.

    >>> len(intersection_candidates(t)), len(lattice_candidates(t))
    (4, 0)
    >>> expression_cost(t), expression_cost(d.result), expression_cost(direct_grouping(t).result)
    (35, 27, 27)
    >>> near = example(perturb=True)
    >>> certificate(embed_equation(near),(1,1,-1,-1)).norm
    5
    >>> collective_candidates(near)
    (3, ())
    >>> direct_grouping(near).verify()
    True

The extra column leaves residual 1: the proposed balanced decomposition
would lose that edge even if its exposed ports were restored. The exact gate rejects it. This is an important
negative result: exact cancellation is not necessary for a useful
direct factorization; the direct control can handle the perturbation.
The Gram relation constrains counts but does not recover the named
incidence signatures without A. The geometry is a structural diagnostic,
not an independent equality oracle. The search is restricted to four
rows with two signs of each kind, not all integral relations.

Run the matched upstream and saturation controls (20 upstream expansions,
two saturation rounds and 500 enodes for each saturation mode) with
python -m lattice_filtration_equations.graph_relations. Budgets are
matched within each algorithm, not claimed equivalent across algorithms.
The root comparison above isolates candidate generation. The opt-in grouping
and collective saturation modes use the same e-graph budgets as the old
modes; none is complete e-matching. The collective mode bounds sign patterns
at 100 per semantic signature, not total work.

## From equation-derived line to a typed quotient

Use the primitive signed line discovered from the equation, not an
arbitrary chosen Gram. First express the alternative graph paths

    C(L)*C(A)*C(Q) + C(L)*C(Q)
    C(L)*(C(A)+I)*C(Q)

and check contextual equality. Then choose the first positive
coefficient as pivot. The adapted basis has c as its first column
and the other coordinate columns as its complement (unimodular).
Eliminating the pivot gives direct quotient coordinates
x_j - c_j x_p, independently of the adapted basis inversion.
The typed quotient and its projected metric are checked by the
existing exact certifier. The line's inclusion has pullback 4; its
composition with the quotient is the zero *typed map*, not literal O.

    >>> inc, q, direct, identity = quotient_bridge(t,d)
    >>> inc.pullback() == ((4,),)
    True
    >>> q.verify(), identity.verify()
    (True, True)

This demonstrates a graph-derived candidate organizing a quotient
derivation. No canonical filtration, universal metric identity for
arbitrary assigned edge maps, or isometry from graph equality is
asserted. The typed path equality is independently checked.

## Observed bounded-search comparison

Both Python 3.10 and 3.12 jobs in PR #24 run 46873331173 produced
identical results for head 42c9647cf7f48a7dad2d8e85776d92a7787e7217.
Upstream elementary and structural searches both retained cost 35,
with path length 1 and contextual equality. All saturation results
were verified, with zero rejected proposals.

| Saturation mode | Cost | Proposals | Created enodes |
| --- | ---: | ---: | ---: |
| plain | 35 | 59 | 32 |
| intersection | 35 | 142 | 103 |
| lattice | 35 | 59 | 32 |
| grouping | 27 | 108 | 70 |
| collective | 27 | 81 | 54 |

All stopped at the two-round budget. Collective used fewer enodes
and proposals than grouping here, but relation enumeration itself
is not included in the proposal count. No runtime or memory advantage
is established. The test family is deliberately small; the results
are not global optimality or general performance guarantees.
The Lean job in that run timed out during the graph bridge proof;
the proof was subsequently reorganized around the six proved
Boolean signatures to avoid unfolding graphs in impossible cases.

## Lazy construction

[LXXX](lazy-lattice.md) makes the grouped expression an executable library
input with symbolic destination cardinalities. It obtains the cancelling line
and its projected metric without constructing the incidence or Gram matrices.
The original contextual and typed quotient checks above remain unchanged.

**Python example source:** [`graph_relations.py`](../src/lattice_filtration_equations/graph_relations.py)
