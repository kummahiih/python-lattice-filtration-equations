# Worked examples III: duality and nonorthogonal decompositions

Continue from [composing filtrations and quotient maps](advanced-lattice-examples.md).
The central question is which mathematical relationships become easier
to see in category-equation notation. Here the geometry is the actual
Euclidean lattice, not the auxiliary row-neighborhood lattice.

## 13. A direct sum of groups is not an orthogonal decomposition

Take L with Gram $`\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$ and the coordinate lines $`U=\mathbb Z e_1`$,
$`V=\mathbb Z e_2`$. The group L is U direct-sum V, but the two directions have
nonzero inner product. The quotient L/U uses the orthogonal projection
of e2, not e2 itself.

    >>> from lattice_filtration_equations.dual_examples import oblique_split, adapted_oblique_split
    >>> from fractions import Fraction as F
    >>> s=oblique_split()
    >>> s.inner
    Fraction(1, 1)
    >>> s.first_norm, s.complement_norm, s.quotient_norm
    (Fraction(2, 1), Fraction(2, 1), Fraction(3, 2))
    >>> [x.rank for x in s.stages]
    [0, 2]

The flag 0 -> U -> L has decreasing successive slopes, so it is
not the canonical filtration. L is semistable (the shortest squared
norm is 2 and the squared covolume is 3). The canonical diagram is
just C(Z)*C(L). A group decomposition does not certify geometric
semistability of the whole filtration.

For an unstable example use $`G=\begin{pmatrix}5&7\cr 7&12\end{pmatrix}`$. The short line is
$`u=e_1-e_2`$ and $`v=2e_1-e_2`$ is a complementary generator. Their basis
change is unimodular; their Gram is $`\begin{pmatrix}3&1\cr 1&4\end{pmatrix}`$.

    >>> basis,g,t=adapted_oblique_split()
    >>> basis
    ((1, -1), (2, -1))
    >>> g == ((3,1),(1,4))
    True
    >>> t.first_norm,t.complement_norm,t.quotient_norm
    (Fraction(3, 1), Fraction(4, 1), Fraction(11, 3))
    >>> [x.rank for x in t.stages]
    [0, 1, 2]

The canonical step uses the projected quotient norm 11/3, not 4.
The two examples have the same possible inclusion diamond, but the
geometry selects different canonical chains. The general nonorthogonal
higher-rank filtration algorithm is still not implemented.

## 14. The dual reverses a non-coordinate canonical filtration

For a lattice with Gram G, its dual basis has Gram $G^{-1}$. If u and v
are coefficient vectors in the original basis and its dual basis,
their pairing is the ordinary integer dot product. The annihilator
of a saturated sublattice A is the sublattice of the dual consisting
of vectors pairing to zero with every vector of A.

    >>> from lattice_filtration_equations.dual_examples import nonorthogonal_dual, pair
    >>> d=nonorthogonal_dual()
    >>> d.dual_gram
    ((Fraction(12, 11), Fraction(-7, 11)), (Fraction(-7, 11), Fraction(5, 11)))
    >>> d.primal[1].basis
    ((1, -1),)
    >>> d.dual[1].basis
    ((1, 1),)
    >>> pair(d.primal[1].basis[0],d.dual[1].basis[0])
    0
    >>> [str(s.quotient_det_squared) for s in d.primal[1:]]
    ['3', '11/3']
    >>> [str(s.quotient_det_squared) for s in d.dual[1:]]
    ['3/11', '1/3']
    >>> d.verify()
    True

The primal canonical inclusion chain is

    C(Z)*C(A)*C(L)

and applying the annihilator reverses the arrows and exchanges the
endpoints, giving

    C(Zd)*C(Ad)*C(Ld)

where Zd is the annihilator of L (zero), Ad is the annihilator of A,
and Ld is the annihilator of zero (the entire dual). In particular
the first dual quotient is the dual of the *last* primal quotient.
The quotient ranks reverse, and squared covolumes reciprocate.

The program independently computes the dual flag, rather than merely
reversing the primal output. To use the integer Gram solver, it clears
rational denominators, computes the flag and divides each squared
covolume by $\mathrm{scale}^{\mathrm{rank}}$. Uniform Gram scaling shifts every slope by
the same constant. The returned full bases are checked to be
unimodular; complementary ranks and the integral pairing establish
the annihilator relationship.

## 15. Equal-slope blocks under duality

The rank-four orthogonal example with squared lengths 1,4,4,16 has
a two-dimensional middle semistable block. Its dual has reciprocal
squared lengths and the opposite ordering.

    >>> from lattice_filtration_equations.dual_examples import orthogonal_dual, dual_filtration
    >>> d=orthogonal_dual()
    >>> [str(s.quotient_det_squared) for s in d.primal[1:]]
    ['1', '16', '16']
    >>> [str(s.quotient_det_squared) for s in d.dual[1:]]
    ['1/16', '1/16', '1']
    >>> d.annihilator_bases[1] == ((0,0,0,1),)
    True

The asymmetry is especially visible with squared lengths 1,1,9.

    >>> e=dual_filtration(((1,0,0),(0,1,0),(0,0,9)))
    >>> [s.rank for s in e.primal]
    [0, 2, 3]
    >>> [s.rank for s in e.dual]
    [0, 1, 3]
    >>> e.verify()
    True

The orthogonal and rank-two computations illustrate the duality
principle; they are not a formal proof for all Euclidean lattices.

## 16. Annihilator duality of a whole refinement diagram

Return to the equal-slope diamond A -> P,Q -> B from the first
collection. Annihilators reverse every inclusion: $B^{\mathrm{ann}}$ is contained
in $P^{\mathrm{ann}}$ and $Q^{\mathrm{ann}}$, which are contained in $A^{\mathrm{ann}}$.

    C(A)*(C(P,Q)+I)*C(B)

becomes

    C(Bd)*(C(Pd,Qd)+I)*C(Ad)

The optional intermediate refinements remain optional; the direct
inclusion reverses too. The labels ending in d denote annihilators,
not the intrinsic duals of the corresponding sublattices.

    >>> from lattice_filtration_equations.dual_examples import dual_diamond
    >>> d=dual_diamond()
    >>> sorted(d.annihilators["Bd"]), sorted(d.annihilators["Ad"])
    ([4], [2, 3, 4])
    >>> d.verify()
    True
    >>> d.compact == d.C("Bd")*(d.C("Pd","Qd")+d.I)*d.C("Ad")
    True
    >>> sorted((op.source,op.sink) for op in d.compact.operations)
    [('Bd', 'Ad'), ('Bd', 'Pd'), ('Bd', 'Qd'), ('Pd', 'Ad'), ('Qd', 'Ad')]

The source and sink sets reverse as well. If the original diagram
terminates its output with O, the dual diagram terminates its input:

    C(A)*(C(P,Q)+I)*C(B)*O
    -> O*C(Bd)*(C(Pd,Qd)+I)*C(Ad)

    >>> d.reversed_from(d.primal.compact*d.primal.O,d.O*d.compact)
    True
    >>> (d.O*d.compact).sinks, (d.O*d.compact).sources
    (set(), {'Ad'})

This is a checked example of reversal, not a universal anti-automorphism
of Python category multiplication. In particular literal I and O
have asymmetric dispatch. The following counterexample shows why
blindly reversing every product is unsafe:

    >>> (d.I*d.O).sinks
    set()
    >>> bool((d.O*d.I).sources)
    True

## 17. Can the solver recover the dual diagram's human form?

    >>> from lattice_filtration_equations import saturate
    >>> results=[saturate(d.expanded,mode=m,max_rounds=3) for m in ("plain","intersection","lattice")]
    >>> [(r.original_cost,r.cost) for r in results]
    [(15, 8), (15, 8), (15, 8)]
    >>> all(r.verify() and d.reversed_from(d.primal.compact,r.expression) for r in results)
    True

Run the examples and compare their symbolic forms:

    python -m lattice_filtration_equations.dual_examples

The key observation is that the same compact expression can describe
the primal and dual refinement diagrams, with the reversal made
visible by the order of factors. Exact metrics and pairing data
remain attached separately. The optimizer does not discover the
mathematical duality theorem on its own.

The next natural step is to explore more complicated direct sums
of semistable pieces and genuinely nonorthogonal higher-rank flags,
where a simple ordering of basis lengths is insufficient.

## Continue

[Worked examples IV: coupled semistable components](coupled-lattice-examples.md).

**Python example source:** [`dual_examples.py`](../src/lattice_filtration_equations/dual_examples.py)
