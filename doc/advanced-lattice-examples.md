# Worked examples II: composing filtrations and quotient maps

These examples continue [the first collection](worked-lattice-examples.md).
They use the real C, I, O, +, *, - algebra, and deliberately distinguish
the meaning of each diagram's edges. Inclusion and quotient-map diagrams
are separate connector contexts; we do not identify their edges merely
because their printed shapes agree.

## 8. Two independent filtrations: a grid of interleavings

Take an orthogonal ambient rank-four lattice with squared basis lengths
1,9,4,9. Its orthogonal summands U and V are the first two and last two
axes. Both summands have two canonical steps. Let M_ij be the direct sum
of the rank-i prefix of U and rank-j prefix of V.

There are six ways of advancing one summand at a time. Writing out each
complete path hides the shared middle:

    >>> from lattice_filtration_equations.advanced_examples import summand_grid, merged_summand_filtration
    >>> from lattice_filtration_equations import context_equal, expression_cost
    >>> e, paths = summand_grid()
    >>> for path in paths:
    ...     print(" -> ".join(path))
    M00 -> M10 -> M20 -> M21 -> M22
    M00 -> M10 -> M11 -> M21 -> M22
    M00 -> M10 -> M11 -> M12 -> M22
    M00 -> M01 -> M11 -> M21 -> M22
    M00 -> M01 -> M11 -> M12 -> M22
    M00 -> M01 -> M02 -> M12 -> M22

Instead, factor the three possible middle pieces and the common entry
and exit:

    C(M00) *
      (C(M10)*C(M20)*C(M21)
       + C(M10,M01)*C(M11)*C(M21,M12)
       + C(M01)*C(M02)*C(M12)) *
    C(M22)

    >>> context_equal(e.expanded,e.compact)
    True
    >>> len(e.expanded.operations), len(e.compact.operations)
    (12, 12)
    >>> expression_cost(e.expanded)
    59
    >>> expression_cost(e.compact)
    23
    >>> e.check_inclusions(e.compact)
    True

The diagram is a grid, not a complete connection between ranks.
For example M10 is not a sublattice of M02. Replacing the middle
with the product of successive rank layers would create false edges:

    >>> e.check_inclusions(e.C("M10","M01")*e.C("M20","M11","M02"))
    False

The algebra makes the allowed combinations explicit.

## 9. Select the canonical chain, merging equal slopes across summands

The six paths in the grid are flags of unit rank increments, not
necessarily slope-ordered, and each splits the last equal-slope block.
The actual canonical stages are selected by ordering slopes, not by
choosing the shortest printed expression:

    >>> e, names, chain, stages, quotients = merged_summand_filtration()
    >>> names
    ('M00', 'M10', 'M11', 'M22')
    >>> print(chain)
    C(M00) * C(M10) * C(M11) * C(M22)
    >>> [(q.rank,q.det_squared) for q in quotients]
    [(1, 1), (1, 4), (2, 81)]
    >>> [a.compare_slope(b) for a,b in zip(quotients,quotients[1:])]
    [-1, -1]
    >>> names in paths
    False

Here both summands contribute a length-3 direction to the last
semistable block. Its rank is two, squared covolume 81, slope $\log3$.
If the last block is refined, the two refinements have equal slopes.
A compact expression describes the canonical step and its two optional
refinements together:

    C(M11) * (C(M21,M12) + I) * C(M22)

    >>> from lattice_filtration_equations.advanced_examples import tied_refinement
    >>> t = tied_refinement()
    >>> t.verify()
    True
    >>> t.nodes["M21"].quotient(t.nodes["M11"]).compare_slope(t.nodes["M22"].quotient(t.nodes["M21"]))
    0

This is a way to reason about how two filtrations merge: the canonical
chain is a geometric selection from a larger symbolic diagram, with
a new direct inclusion for the tied block. The equality of diagrams
does not by itself prove the slope ordering.

## 10. Intersection, sum, and quotient exchange

In an orthogonal lattice with squared lengths 1,4,9,16, take A to span
axes 1,2 and B to span axes 2,3. Their intersection M spans axis 2
and their sum J spans axes 1,2,3. Both are saturated coordinate lattices.
The diamond

    C(M)*C(A)*C(J) + C(M)*C(B)*C(J)
    = C(M)*C(A,B)*C(J)

lets us see the two complementary increments without confusing
graph addition with the sum of lattice subgroups.

    >>> from lattice_filtration_equations.advanced_examples import meet_join_diamond
    >>> d = meet_join_diamond()
    >>> d.verify()
    True
    >>> A,B,M,J = (d.nodes[k] for k in ("A","B","M","J"))
    >>> (A.rank+B.rank, M.rank+J.rank)
    (4, 4)
    >>> (A.det_squared*B.det_squared,M.det_squared*J.det_squared)
    (144, 144)
    >>> A.quotient(M) == J.quotient(B)
    True
    >>> B.quotient(M) == J.quotient(A)
    True

The quotient exchange is an equality of actual coordinate projection
lattices in this special orthogonal case. It is not a general metric
identity for arbitrary Euclidean sublattices: for two coordinate lines
in Gram $`\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$, the product of their squared lengths is 4, but
the ambient squared covolume is 3. Angles matter.

    >>> 2*2, 2*2-1*1
    (4, 3)

## 11. An actual nonorthogonal quotient tower

Consider a rank-three lattice with Gram

$$
\begin{pmatrix}4&1&1\cr 1&9&2\cr 1&2&16\end{pmatrix}
$$

Its leading principal determinants are 4,35,539, so it is positive
definite. Choose the saturated flag $`A=\mathrm{span}_{\mathbb Z}(e_1)`$, $`B=\mathrm{span}_{\mathbb Z}(e_1,e_2)`$.
We do not claim that this chosen flag is canonical. Write $`Q_0=L`$,
$`Q_1=L/A`$, $`Q_2=L/B`$, with quotient metrics defined by orthogonal projection.

    >>> from lattice_filtration_equations.advanced_examples import quotient_tower, matmul, projected_gram
    >>> q = quotient_tower()
    >>> from fractions import Fraction as F
    >>> q.projections[1] == ((0,F(-1,4),F(-1,4)),(0,1,0),(0,0,1))
    True
    >>> q.projections[2] == ((0,0,F(-1,5)),(0,0,F(-1,5)),(0,0,1))
    True
    >>> projected_gram(q.gram,1)
    ((Fraction(35, 4), Fraction(7, 4)), (Fraction(7, 4), Fraction(63, 4)))
    >>> projected_gram(q.gram,2)
    ((Fraction(77, 5),),)

These are not submatrices of the original Gram. For instance the
projected e3 is e3-(e1+e2)/5, not a lattice vector of L. The quotient
lattice lives in the orthogonal complement; its metric is preserved
by carrying this rational data alongside the symbolic nodes.

The two ways of projecting from Q0 to Q2 agree:

    >>> matmul(q.edge_map(1,2),q.edge_map(0,1)) == q.edge_map(0,2)
    True

Thus the symbolic shape

    C(Q0)*C(Q1)*C(Q2) + C(Q0)*C(Q2)
    = C(Q0)*(C(Q1)+I)*C(Q2)

has a concrete commuting quotient diagram behind it. The graph
identity alone would not prove map composition. We explicitly check
the rational projection matrices, their idempotence, self-adjointness
for G, the kernels, and their composition.

    >>> print(q.expanded)
    C(0) * C(1) * C(2) + C(0) * C(2)
    >>> print(q.compact)
    C(0) * (C(1) + I) * C(2)
    >>> q.verify()
    True
    >>> q.check_maps(q.C(2)*q.C(1))
    False

This is a first concrete map-aware example, not a general category of
Euclidean lattice morphisms. Edge maps are uniquely assigned by the
nested quotient kernels in this example. In a diagram with parallel
nonidentical morphisms, the current graph algebra would need additional
labels or a richer interpretation to distinguish them.

## 12. Compare human forms and automatic search

    >>> from lattice_filtration_equations import saturate
    >>> r = saturate(q.expanded,mode="plain",max_rounds=3)
    >>> print(r.expression)
    C(0) * (C(1) + I) * C(2)
    >>> r.original_cost, r.cost
    (9, 7)
    >>> r.verify() and q.check_maps(r.expression)
    True

Run the new collection:

    python -m lattice_filtration_equations.advanced_examples

The program compares plain, intersection and lattice-guided search
against the hand-written grid, tied-block and meet/join expressions
and checks the quotient tower with all three modes. Search costs
and timings are observations; the human forms are mathematical
explanations, not guaranteed optimality targets.

## Continue

[Worked examples III: duality and nonorthogonal decompositions](dual-lattice-examples.md).

**Python example source:** [`advanced_examples.py`](../src/lattice_filtration_equations/advanced_examples.py)
