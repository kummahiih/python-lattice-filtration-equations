"""Embed the edges of a category equation into an integer Euclidean lattice.

The rows correspond to vertices with outgoing edges and the columns to
vertices with incoming edges. The lattice is on integer row coefficients.
No graph callbacks are executed.
"""
from dataclasses import dataclass
from operator import index
from typing import Hashable


def _order(labels):
    return tuple(sorted(labels, key=lambda x: (type(x).__module__,
                                              type(x).__qualname__, repr(x))))


@dataclass(frozen=True)
class GraphEmbedding:
    rows: tuple[Hashable, ...]
    columns: tuple[Hashable, ...]
    neighborhoods: tuple[frozenset[Hashable], ...]
    regularizer: int
    sinks: frozenset[Hashable] = frozenset()
    sources: frozenset[Hashable] = frozenset()
    is_identity: bool = False
    is_zero: bool = False

    @property
    def adjacency(self):
        return tuple(tuple(int(c in ns) for c in self.columns)
                     for ns in self.neighborhoods)

    @property
    def gram(self):
        """G = A A^T + regularizer I, computed by set intersections."""
        return tuple(tuple(len(a & b) + (self.regularizer if i == j else 0)
                           for j, b in enumerate(self.neighborhoods))
                     for i, a in enumerate(self.neighborhoods))

    def pair_gram(self, i: int, j: int):
        """Principal block for distinct rows in the given order.

        Accept ordinary Python indices, including negative positions.
        Normalize and bounds-check both before testing for aliases.
        """
        positions = range(len(self.neighborhoods))
        i, j = positions[index(i)], positions[index(j)]
        if i == j:
            raise ValueError("A pair requires distinct rows")
        a, b = self.neighborhoods[i], self.neighborhoods[j]
        cross = len(a & b)
        return ((len(a) + self.regularizer, cross),
                (cross, len(b) + self.regularizer))


def embed_equation(term, regularizer: int = 1) -> GraphEmbedding:
    """Use the category library's stored directed edges, not its printer."""
    if type(regularizer) is not int or regularizer <= 0:
        raise ValueError("regularizer must be a positive integer")
    outgoing = {}
    columns = set()
    for edge in term.operations:
        outgoing.setdefault(edge.source, set()).add(edge.sink)
        columns.add(edge.sink)
    rows = _order(outgoing)
    return GraphEmbedding(rows, _order(columns),
                          tuple(frozenset(outgoing[r]) for r in rows),
                          regularizer, frozenset(term.sinks),
                          frozenset(term.sources), term.is_identity(), term.is_zero())
