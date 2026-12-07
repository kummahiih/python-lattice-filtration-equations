# CIX — Two ways to group lattice directions

Imagine growing a circle around the origin of a grid. The first direction
appears when the circle touches its first nonzero lattice point. Another
direction appears when it reaches a point outside the first line.

This is the **minima filtration**: at radius $r$, take the real span
of all lattice vectors of length at most $r$. Equal thresholds enter
together. The **canonical degree filtration** instead asks whether a
lower-rank sublattice is unusually small relative to its dimension,
using covolume (length in dimension one, area in dimension two).

## Three grids

| Grid | Squared successive minima | Minima stage ranks | Canonical stage ranks |
| --- | --- | --- | --- |
| Square, Gram `((1,0),(0,1))` | 1, 1 | 0 → 2 | 0 → 2 |
| Rectangle, Gram `((1,0),(0,4))` | 1, 4 | 0 → 1 → 2 | 0 → 1 → 2 |
| Tilted, Gram `((6,3),(3,7))` | 6, 7 | 0 → 1 → 2 | 0 → 2 |

The tilted grid is the surprise. Its shortest direction has squared
length 6 and an independent direction appears at squared length 7.
Nevertheless its fundamental parallelogram has squared area 33.
The rank-two canonical criterion inserts a line only when its squared
length $a$ satisfies $a^2\lt D$, where $D$ is the squared area.
Here $36\gt33$, so no line is destabilizing: the whole lattice is
semistable. Shortest first does not mean canonically split first.

The rank chains are not themselves a proof that two arbitrary flags
agree. Here the exact solvers certify the length thresholds and the
canonical stages separately. The minima stages refer to real spans
(or their saturated intersections with the lattice), not necessarily
the integer span of the selected independent short vectors.

## Try it

```bash
python -m lattice_filtration_equations.minima_filtration_examples
```

    >>> from lattice_filtration_equations.minima_filtration_examples import compare
    >>> compare(((6, 3), (3, 7))) == ((6, 7), (0, 1, 2), (0, 2))
    True
    >>> compare(((1, 0), (0, 4))) == ((1, 4), (0, 1, 2), (0, 1, 2))
    True
    >>> compare(((1, 0), (0, 1))) == ((1, 1), (0, 2), (0, 2))
    True

The [Euclidean minima certificate](euclidean-minima-certificates.md)
and [canonical examples](worked-lattice-examples.md) provide the
existing implementations. To connect the canonical stages to the
category equations, use the existing encoder:

    >>> from lattice_filtration_equations import canonical_filtration, filtration_equations
    >>> eq = filtration_equations(canonical_filtration(((6, 3), (3, 7))))
    >>> sorted((eq.stages[a].rank, eq.stages[b].rank) for a, b in eq.chain_edges)
    [(0, 2)]

The graph encodes the computed canonical flag; it does not decide the
metric inequality. This is a classical two-dimensional application
example, not a new general filtration algorithm.

Source connection: [research neighbors](../neighbors.md), Papers 2
and 3 share the pinned
[MinimaFiltration definition](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean#L591-L595).
The exact examples above are independent illustrations, not reproduced
paper algorithms. Paper PDFs and upstream Lean proof builds were not
independently verified here.

**Python example source:** [`minima_filtration_examples.py`](../src/lattice_filtration_equations/minima_filtration_examples.py)
