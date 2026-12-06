# Certified lattice-guided transformation

The Lean module [CertifiedTransformation](../lean/CertifiedTransformation.lean)
connects three previously separate facts: the geometric certificate, the
actual C,+,* factorization, and preservation of the graph boundary using
the upstream I/O dispatch model.

For distinct rows with finite duplicate-free neighborhoods X and Y, the
model computes $c=|X\cap Y|$, $x=|X\setminus Y|$ and $y=|Y\setminus X|$
from the same lists that define the row-star expressions. It forms
$`G=\begin{pmatrix}c+x+r&c\cr c&c+y+r\end{pmatrix}`$. A positive integer regularizer r, nonempty
common neighborhood, and $(x+y+2r)^2\lt \det G$ select the proposal.

The main theorem, `guidedCandidate_sound`, assumes the original ordinary
term's edges consist of those two stars and the unchanged rest. If the
gate returns a proposal, the proposal has the computed destabilizing
certificate and equals the original under contextual equality (sinks,
sources, edges and literal kind in the fixed-connector model). It uses
the actual category operators rather than merely asserting equality of
adjacency matrices. The delta-repair proof removes only extra exposed
ports and adds missing ones with C(S)*O + O*C(T), without changing edges.

The geometry is a selector, not a premise needed for graph equality.
The underlying factorization remains sound even when the gate rejects it.
The bridge does not prove a reduction in cost or runtime, that the
difference direction is the shortest vector, or that Python's entire
canonical filtration implementation or e-graph is verified.

## Executable Python counterpart

This demonstrates the same neighborhood counts and source-terminated
example using the original category equations API:

    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations import lattice_candidates, context_equal
    >>> I, O, C = from_operator(lambda a,b: None)
    >>> original = (C(10)*C(1,2,3,4,5,6,7) + C(11)*C(1,2,3,4,5,6,8))*O
    >>> candidate, = lattice_candidates(original)
    >>> candidate.gram
    ((8, 6), (6, 8))
    >>> candidate.filtration[1].basis
    ((1, -1),)
    >>> candidate.filtration[1].det_squared
    4
    >>> context_equal(candidate.expression, original)
    True
    >>> candidate.expression.sources == set()
    True
    >>> candidate.expression.sinks == {10,11}
    True

The Python selector is stricter: it runs exact rank-two canonical
filtration and demands its first nontrivial stage be the difference line.
The Lean bridge currently checks the destabilizing inequality directly,
without claiming a proof of the Gauss-reduction selection algorithm.
