"""Symbolic periodic repetition of finite, labeled geometric category motifs.

The periods are a certified independent finite set of translation vectors.
The infinite orbit is never materialized; finite patches are ordinary
category terms. Periodic equality, space-group discovery and physical
forces are deliberately outside this module.
"""
from dataclasses import dataclass
from itertools import product

from category_equations import Identity, Zero
from sympy import Matrix
from .geometry import (Vector, generator_labels, _coordinate, _normal,
                       _map_vector, _transform, d)


@dataclass(frozen=True, eq=False)
class PeriodicCrystal:
    motif: object
    periods: tuple

    def __post_init__(self):
        labels = generator_labels(self.motif)
        if not labels:
            raise ValueError("a periodic motif needs at least one geometric endpoint")
        if any(isinstance(v, Identity) for v in self.motif.sources | self.motif.sinks):
            raise ValueError("periodic motifs cannot expose the identity sentinel")
        periods = tuple(Vector(v) for v in self.periods)
        dim = len(_coordinate(labels[0]))
        if not periods or any(len(v) != dim for v in periods):
            raise ValueError("period vectors must be nonempty and match motif dimension")
        basis = Matrix.hstack(*(Matrix(v) for v in periods))
        if _normal((basis.T*basis).det()).is_zero is not False:
            raise ValueError("period vectors must be provably linearly independent")
        object.__setattr__(self, "periods", periods)

    @property
    def dimension(self):
        return len(self.periods[0])

    @property
    def rank(self):
        return len(self.periods)

    def cell(self, indices):
        """One motif translated by the specified integer cell indices."""
        indices = tuple(indices)
        if len(indices) != self.rank or any(type(i) is not int for i in indices):
            raise ValueError("expected one integer index per period")
        delta = Vector(sum(k*v[j] for k, v in zip(indices, self.periods))
                       for j in range(self.dimension))
        return d(self.motif, delta)

    def patch_ranges(self, *ranges):
        """Union of finitely many cells. Ranges correspond to ordered periods."""
        if len(ranges) != self.rank or any(not isinstance(r, range) for r in ranges):
            raise ValueError("expected one finite range per period")
        result = Zero(self.motif.operator)
        for indices in product(*ranges):
            result = result + self.cell(indices)
        return result

    def patch(self, radius=1):
        """Symmetric coefficient box of cells, including the origin cell."""
        if type(radius) is not int or radius < 0:
            raise ValueError("radius must be a nonnegative integer")
        return self.patch_ranges(*(range(-radius, radius+1) for _ in self.periods))

    def _transformed(self, kind, parameter, plane=None):
        # Translations affect the motif only. Linear transforms also change
        # periods; labels have no effect on their vectors.
        periods = self.periods
        if kind in ("t", "s", "f"):
            periods = tuple(_map_vector(v, kind, parameter, plane) for v in periods)
        motif = _transform(self.motif, kind, parameter, plane)
        return PeriodicCrystal(motif, periods)

    def __add__(self, other):
        if not isinstance(other, PeriodicCrystal):
            return NotImplemented
        if self.periods != other.periods or self.motif.operator != other.motif.operator:
            raise ValueError("periodic union requires the same ordered periods and connector")
        return PeriodicCrystal(self.motif+other.motif, self.periods)

    def __str__(self):
        return f"p({self.motif}, {self.periods})"


def p(motif, periods):
    """Represent the infinite union of integer translates of a finite motif."""
    return PeriodicCrystal(motif, tuple(periods))
