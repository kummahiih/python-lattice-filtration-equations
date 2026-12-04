# Corpus D: local quotients of factored lattices

The same lattice can be left as a repeated small block and an optional
one-feature bridge, or as a weighted graph equation with private
rectangles and a bridge. Select a row before evaluating its incident
arrows. Cross Gram entries are weighted common-feature sums. They may
vanish by absence of a common feature or by signed cancellation.

For example, with two private blocks and regularizer 1, adding a bridge
from the second row in block 0 and the first row in block 1 to a new
feature makes the first two blocks one coordinate component. Eliminate
the second row of block 0. Its squared norm is 3 and both surviving
query rows meet it with pairing 1. Their old cross entry was zero, and
the projected cross entry is now -1/3.

    >>> from fractions import Fraction
    >>> from lattice_filtration_equations.factored_lattice import (
    ...     Family, LocalOracle, WeightedGraph, quotient_restriction,
    ... )
    >>> case = Family("B", 32)
    >>> oracle = LocalOracle(WeightedGraph.from_family(case).entry)
    >>> quotient = quotient_restriction(oracle, 1, (0, 2))
    >>> quotient
    ((Fraction(5, 3), Fraction(-1, 3)), (Fraction(-1, 3), Fraction(8, 3)))
    >>> len(oracle.requested)
    6

The six entries are the upper triangle on three named rows, not a
claim that six queries are unavoidable. The factored conventional
oracle has the same opportunity. The dense validation oracle appears
only in tests. No total bit score can be obtained from this example.

The exact [scope](../research/mdl/corpus-d/PROTOCOL.md) covers the
whole family, not just this example. Lean checks the no-overlap sum,
the signed control and cleared quotient correction, not the
geometric derivation of the projected quotient metric.
