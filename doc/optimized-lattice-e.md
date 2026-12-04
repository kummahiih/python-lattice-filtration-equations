# Corpus E: keep the pieces through successive deductions

Corpus D used a weighted graph or a factored matrix to ask for a
local quotient metric. Here the same decomposition is used again
for rank, determinant, covolume, two successive projected quotients,
and metric duality. [The map](../research/mdl/corpus-e/OPERATION-MAP.md)
fixes what is included and where the shortcuts require exact weights.

With regularizer 1, the bridge on two named pairs changes the
full Gram determinant to 21. Eliminating the first named row
induces a negative cross pairing; eliminating the next row gives
a positive one for a different surviving pair. It is not safe to
reuse the initial sparsity pattern as the projected metric.

    >>> from fractions import Fraction
    >>> from lattice_filtration_equations.factored_lattice import Family
    >>> from lattice_filtration_equations.optimized_lattice import elimination_summary
    >>> bridge = Family("B", 2)
    >>> m = elimination_summary(bridge)
    >>> m == elimination_summary(bridge, graph=True)
    True
    >>> m["determinant"], m["full_one_det"], m["full_two_det"]
    (Fraction(21, 1), Fraction(7, 1), Fraction(21, 8))
    >>> m["local_one"][0][1], m["local_two"][0][1]
    (Fraction(-1, 3), Fraction(1, 8))
    >>> m["dual_determinant"]
    Fraction(1, 21)

The graph version reads the affected four-row component and reuses
one private determinant for the untouched repetitions. The ordinary
version can use a rank-one determinant update instead of expanding
that four-row block. Both reuse the same geometric quotient theorem.
The symbolic degree is minus the logarithm of positive covolume;
the executable checks use exact Gram determinants rather than
rounding a square root or logarithm. The dense test oracle expands the
whole input. The graph routine may form its active block, which is the
whole Gram only when all rows are touched, as in the two-block bridge.
These examples do not assert
that the shortest proof, the fastest implementation, or a full
canonical filtration has been found.

## Reusable Python lemmas

Use the public module
[lattice_filtration_equations.factored_metric](../src/lattice_filtration_equations/factored_metric.py)
with exact integers or fractions:

- `certify_factor_split` accepts a proposed partition of sparse weighted
  basis rows. It checks only cross-block pairs sharing a feature, and
  accepts genuine signed cancellation. A nonzero cross term rejects it.
- `orthogonal_block_invariants` consumes verified orthogonal local Gram
  blocks and their multiplicities. It returns rank, Gram determinant,
  squared covolume and dual Gram determinant without repeating blocks.
- `ProjectedMetric.project_away` returns the next lazy quotient oracle
  and positive pivot. Chain calls for staged elimination, then
  `restrict` to the required surviving basis labels.

For example, four copies of one two-row Gram block:

    >>> from lattice_filtration_equations.factored_metric import orthogonal_block_invariants
    >>> v = orthogonal_block_invariants(((((3, 1), (1, 3)), 4),))
    >>> v.rank, v.gram_determinant, v.dual_gram_determinant
    (8, Fraction(4096, 1), Fraction(1, 4096))

The block-product function assumes a verified split. The projected
oracle assumes symmetric positive definite input and valid basis labels.
Neither routine discovers an arbitrary lattice decomposition.
