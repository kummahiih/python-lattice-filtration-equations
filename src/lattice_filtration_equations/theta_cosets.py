"""Exact sparse theta coefficients of a rational translate in a Gram chart."""

from collections import Counter
from fractions import Fraction

from .euclidean_minima import _box, _coords, _lattice, _points, distance_squared
from .shell_counts import _nonnegative
from .transformations import Lattice


def coset_shell_counts(lattice, shift, max_squared_norm, *, max_candidates=100_000):
    """Count squared norms in shift + Z^n up to an inclusive exact cutoff.

    The shift uses coefficient coordinates. Return a sparse dictionary keyed
    by Fraction. Only positive multiplicities within the cutoff are stored.
    The existing exact coordinate-box enumerator supports ranks 1 through 4.
    """
    _lattice(lattice)
    target = tuple(-x for x in _coords(shift, lattice.rank))
    bound = _nonnegative(max_squared_norm)
    box, candidates = _box(lattice, target, bound, max_candidates)
    shells = Counter()
    if candidates:
        for point in _points(box):
            norm = distance_squared(lattice, point, target)
            if norm <= bound:
                shells[norm] += 1
    return dict(sorted(shells.items()))


def main():
    even = Lattice("2Z", ((4,),))
    for label, shift in (("even", 0), ("odd", Fraction(1, 2))):
        counts = coset_shell_counts(even, (shift,), 9)
        print(label, [(str(norm), count) for norm, count in counts.items()])


if __name__ == "__main__":
    main()
