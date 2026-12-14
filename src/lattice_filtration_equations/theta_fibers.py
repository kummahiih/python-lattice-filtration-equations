"""Exact theta shell counts by shifted fibers of a primitive coordinate prefix."""

from collections import Counter
from fractions import Fraction

from .euclidean_minima import _box, _budget, _coords, _lattice, _points, distance_squared
from .shell_counts import _nonnegative
from .theta_cosets import coset_shell_counts
from .transformations import Lattice, prefix_inclusion, prefix_quotient


def _validate_prefix(lattice, prefix_rank):
    _lattice(lattice)
    if type(prefix_rank) is not int or not 0 <= prefix_rank <= lattice.rank:
        raise ValueError("Expected a prefix rank from zero to the lattice rank")


def _lift_prefix(quotient, vector, rank):
    return tuple(sum(h * j for h, j in zip(row, vector))
                 for row in quotient.lift[:rank])


def fiber_shell_counts(lattice, prefix_rank, shift, max_squared_norm, *,
                       max_candidates=100_000):
    """Count the coset in an adapted basis using its projected quotient.

    Coordinates of shift are in the supplied basis. max_candidates bounds the
    sum of quotient and fiber box sizes. An endpoint split enumerates once.
    Returns the same sparse coefficients as ambient coset_shell_counts.
    """
    _validate_prefix(lattice, prefix_rank)
    shift = _coords(shift, lattice.rank)
    bound = _nonnegative(max_squared_norm)
    if prefix_rank in (0, lattice.rank):
        return coset_shell_counts(lattice, shift, bound, max_candidates=max_candidates)

    fiber = prefix_inclusion(lattice, prefix_rank, "fiber").source
    quotient = prefix_quotient(lattice, prefix_rank, "quotient")
    base = quotient.map.target
    target = tuple(-s for s in shift[prefix_rank:])
    box, used = _box(base, target, bound, max_candidates)
    shells = Counter()
    if not used:
        return {}
    for y in _points(box):
        base_norm = distance_squared(base, y, target)
        if base_norm > bound:
            continue
        v = tuple(i - t for i, t in zip(y, target))
        # The orthogonal representative has first coordinates -A^{-1} B v.
        lift = _lift_prefix(quotient, v, prefix_rank)
        center = tuple(t - s for t, s in zip(lift, shift))
        residual = bound - base_norm
        inner, count = _box(fiber, center, residual, max_candidates)
        used += count
        if used > max_candidates:
            raise ValueError("Combined quotient and fiber boxes exceed candidate budget")
        if count:
            for x in _points(inner):
                norm = distance_squared(fiber, x, center)
                if norm <= residual:
                    shells[base_norm + norm] += 1
    return dict(sorted(shells.items()))


def first_fiber_obstruction(lattice, prefix_rank, *, max_candidates=100_000):
    """First unshifted norm where the split product overcounts, and by how much.

    Return None exactly when all fibers are integrally centered. The search
    radius comes from a nonintegral column of the orthogonal section.
    """
    _validate_prefix(lattice, prefix_rank)
    _budget(max_candidates)
    if prefix_rank in (0, lattice.rank):
        return None
    quotient = prefix_quotient(lattice, prefix_rank, "quotient")
    base = quotient.map.target
    columns = zip(*quotient.lift[:prefix_rank])
    bounds = [base.gram[i][i] for i, col in enumerate(columns)
              if any(entry.denominator != 1 for entry in col)]
    if not bounds:
        return None
    best = min(bounds)
    zero = (Fraction(0),) * base.rank
    box, _ = _box(base, zero, best, max_candidates)
    multiplicity = 0
    for y in _points(box):
        norm = distance_squared(base, y, zero)
        if norm > best:
            continue
        if all(v.denominator == 1 for v in _lift_prefix(quotient, y, prefix_rank)):
            continue
        if norm < best:
            best, multiplicity = norm, 0
        multiplicity += 1
    return best, multiplicity


def main():
    lattice = Lattice("skew plane", ((4, 1), (1, 5)))
    print("first split-product excess:", first_fiber_obstruction(lattice, 1))
    for shift in ((0, 0), (Fraction(1, 2), 0)):
        counts = fiber_shell_counts(lattice, 1, shift, 6)
        print(shift, [(str(norm), count) for norm, count in counts.items()])


if __name__ == "__main__":
    main()
