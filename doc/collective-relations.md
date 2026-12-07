# Worked examples VI: collective relations and unpaired discovery

The [previous examples](automatic-discovery.md) could combine two
matching rank-two blocks. This collection asks whether three or more
components can collectively create a canonical stage and whether the
symbolic description makes that relationship visible.

## 27. A relation that cannot be found by the pairwise generator

Let $`H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$ and $G=K\otimes H$, with

$$
K=\begin{pmatrix}16&-5&-11\cr -5&5&1\cr -11&1&10\end{pmatrix}
$$

The components individually have Gram 16H, 5H and 10H. For matching
generators the collective combination $c=(1,1,1)$ has Gram

$$
G(c)=\sum_i c_i^2G_{ii}+\sum_{i\lt j}c_ic_j(G_{ij}+G_{ji}).
$$

Here the diagonal contribution is 31H and the cross contribution
is -30H. The entire sum has Gram H. This is why the mixed component
is short: the cancellation requires all three terms. The formula
works for arbitrary integral coefficients and symmetric block Grams;
the bounded search uses coefficients 0,+1,-1.

    >>> from lattice_filtration_equations.collective import collective_example
    >>> pairwise,r,m=collective_example()
    >>> pairwise.found, pairwise.stop_reason
    (False, 'no_certificate')
    >>> r.found, r.certificate.canonical
    (True, True)
    >>> r.steps[0].combination
    (1, 1, 1)
    >>> m.generators
    ((1, 0, 1, 0, 1, 0), (0, 1, 0, 1, 0, 1))
    >>> m.diagonal == ((62,31),(31,62))
    True
    >>> m.cross == ((-60,-30),(-30,-60))
    True
    >>> m.gram == ((2,1),(1,2))
    True
    >>> [str(q.det_squared) for q in r.certificate.quotients]
    ['3', '48', '4563/16']
    >>> r.certificate.ranks
    (0, 2, 4, 6)

The first stage is $`W=\mathrm{span}_{\mathbb Z}(e_1+e_3+e_5,e_2+e_4+e_6)`$.
The old pairwise generator cannot propose this first stage; a
certified strictly increasing flag must be the canonical one, so
it cannot replace W with a different stage. The wider generator
finds W and certifies the full flag. This is a limitation of that
specific pairwise candidate family, not a proof that all pairwise
basis-reduction algorithms fail.

    >>> from lattice_filtration_equations.coupled_examples import block_gram, reverse_dual_flag
    >>> from lattice_filtration_equations.collective import COLLECTIVE_K
    >>> from lattice_filtration_equations.discovery import discovered_diagram
    >>> r,chain=discovered_diagram(block_gram(COLLECTIVE_K),max_support=3)
    >>> print(chain)
    C(L0) * C(L2) * C(L4) * C(L6)
    >>> reverse_dual_flag(r.certificate).canonical
    True

The default max_support=2 remains the original pairwise control.
Increasing it allows more signed components, with combinatorial
growth in candidate count. The certificate is separate from the
choice of candidate generator.

## 28. No prescribed pairing: a rank-one plus rank-two flag

The next example takes the rank-three Gram

$$
\begin{pmatrix}12&-6&-6\cr -6&5&2\cr -6&2&4\end{pmatrix}
$$

and does not divide the input into coordinate pairs. Candidate
generators use individual coordinate vectors and signed sums of
up to max_support entries. Rank-two candidate sublattices are made
by two successive unimodular replacements. Equal rational spans
are deduplicated because the proposed prefixes are saturated.
The first complementary basis is retained; this can miss later
moves available from another complement.

    >>> from lattice_filtration_equations.collective import UNPAIRED_G, discover_unpaired_flag
    >>> r=discover_unpaired_flag(UNPAIRED_G,max_support=2)
    >>> r.found
    False
    >>> r=discover_unpaired_flag(UNPAIRED_G,max_support=3)
    >>> r.certificate.ranks
    (0, 1, 3)
    >>> r.steps[0].generators
    ((1, 1, 1),)
    >>> [str(q.det_squared) for q in r.certificate.quotients]
    ['1', '12']
    >>> r.certificate.canonical
    True

The short line is Z(e1+e2+e3), and its projected quotient has
a rank-two semistable Gram isometric to $`\begin{pmatrix}4&2\cr 2&4\end{pmatrix}`$. The algorithm
compares slopes across different ranks using integer powers of exact
squared covolumes. A rank-one-only search cannot certify this flag:

    >>> discover_unpaired_flag(UNPAIRED_G,widths=(1,)).found
    False

The certificate checks unimodularity, all projected quotient
metrics, semistability, and strict slope order. This is a bounded
candidate search without prescribed pairing, not a general
higher-rank canonical filtration algorithm. Quotient ranks above
two and more general basis changes still need support.

    >>> r=discover_unpaired_flag(UNPAIRED_G,max_candidates=1)
    >>> r.found,r.stop_reason,r.examined
    (False, 'candidate_budget', 1)

The budget counts distinct candidate metric evaluations per search
state, not enumeration time or the cost of checking the final
certificate. No certificate means inconclusive, not semistable.

## 29. A reusable symbolic selection identity

Write W_c for the saturated sublattice of matching generators with
coefficient vector c. The Gram identity above gives its metric.
Each candidate in this example has a unit pivot, so it extends
to an integral basis and is a strict rank-two intermediate
sublattice. Let S be all proposed labels and T a nonempty selected
subset. Use the same connector and actual category-equation operations:

    F = C(Z)*(C(*S)+I)*C(L)
    R = C(Z)*(C(*(S-T))+I)*C(L)
    F - R + C(Z)*O + O*C(L) = C(Z)*C(*T)*C(L)

When S-T is empty use R=C(Z)*C(L) instead. The equation removes
rejected inclusion edges and the bypass and restores the interfaces.
It holds for any distinct intermediate labels and nonempty T within
S, with valid start/end labels. It does not assert that graph +
is addition of vectors or that selecting a subdiagram proves
canonicity. Geometry determines T.

    >>> from lattice_filtration_equations.collective import collective_selection,select_branches
    >>> candidates,s=collective_selection()
    >>> len(candidates)
    13
    >>> s.accepted
    ('W+++',)
    >>> candidates["W+++"][0]
    (1, 1, 1)
    >>> s.verify()
    True
    >>> print(s.target)
    C(Z) * C(W+++) * C(L)
    >>> s.target.sinks,s.target.sources
    ({'Z'}, {'L'})
    >>> select_branches(("a","b","c"),("a","c")).verify()
    True

The same symbolic identity is reusable when the geometry selects
a different family. Here it exposes the three-component relation
in a human-readable label instead of burying it in a basis matrix.
The coefficient and metric data remain attached to that label.

    >>> from category_equations import Equal
    >>> print(Equal.factor_diagram(s.selection,s.I,s.O,s.C))
    C(Z) * C(W+++) * C(L)
    >>> from lattice_filtration_equations import saturate,context_equal
    >>> r=saturate(s.selection,mode="lattice",structural=True,max_rounds=2,max_nodes=1000)
    >>> r.cost, r.verify(), context_equal(r.expression,s.target)
    (5, True, True)

Run the executable comparisons:

    python -m lattice_filtration_equations.collective

The structural rule in the upstream category equations library
already handles this larger selection diagram. No upstream change
is needed for these examples. The next steps are more general
basis reduction, certificates for larger semistable blocks, and
a more systematic measure of human readability.

## Continue

[Typed lattice transformations and commuting diagrams](transformation-calculus.md).

**Python example source:** [`collective.py`](../src/lattice_filtration_equations/collective.py)
