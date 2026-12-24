"""CCXIV. Merge tensor grades by exact slope, retaining their factor labels."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from ._rational import native_fraction
from .dual_examples import rational_filtration
from .tensor_geometry import _budget, _expand_det


@dataclass(frozen=True)
class TensorGrade:
    """One jump with its rank, squared covolume and one-based factor pairs."""

    rank: int
    det_squared: Fraction
    pairs: tuple[tuple[int, int], ...]


def quotient_data(gram):
    """Read (rank, squared covolume) of each nonzero successive quotient."""
    return tuple((s.quotient_rank, s.quotient_det_squared)
                 for s in rational_filtration(gram)[1:])


def _grades(values, limit):
    rows = []
    for item in values:
        if len(rows) == limit:
            raise ValueError("Tensor grid exceeds pair budget")
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise ValueError("Expected (rank, squared covolume) pairs")
        rank, det = item
        if type(rank) is not int or rank <= 0:
            raise ValueError("Expected a positive integer rank")
        if type(det) not in (int, Fraction) or det <= 0:
            raise ValueError("Expected a positive integer or Fraction for squared covolume")
        rows.append((rank, native_fraction(det)))
    if not rows:
        raise ValueError("Expected a nonempty factor")
    return rows


def tensor_grades(left, right, *, max_pairs=4096, max_bits=1_000_000):
    """Order and merge supplied (rank, squared covolume) data by slope.

    Each position counts separately, even for equal input values. Raising
    normalized squared covolumes to a common power gives exact rational keys.
    This calculation assumes the supplied grades. It constructs no basis
    and makes no stability decision.
    """
    _budget(max_pairs)
    _budget(max_bits)
    a = _grades(left, max_pairs)
    b = _grades(right, max_pairs // len(a))
    power = lcm(*(r for r, _ in a + b))
    groups = defaultdict(list)
    for i, (r, d) in enumerate(a, 1):
        for j, (s, e) in enumerate(b, 1):
            key = _expand_det(((d, power // r), (e, power // s)), max_bits)
            groups[key].append((i, j))

    result = []
    for key in sorted(groups):
        rank = 0
        factors = []
        for i, j in groups[key]:
            r, d = a[i-1]
            s, e = b[j-1]
            rank += r * s
            factors.extend(((d, s), (e, r)))
        result.append(TensorGrade(rank, _expand_det(factors, max_bits), tuple(groups[key])))
    return tuple(result)


def main():
    left = ((2, 1), (1, 4))
    right = ((1, 1), (3, 64))
    print("pairs | jump | cumulative rank | squared covolume of quotient")
    rank = 0
    for grade in tensor_grades(left, right):
        rank += grade.rank
        print(grade.pairs, grade.rank, rank, grade.det_squared, sep=" | ")


if __name__ == "__main__":
    main()
