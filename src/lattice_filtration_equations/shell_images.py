"""CLXXIX. Euclidean lattices of attainable optimal square records."""
from collections import Counter
from math import isqrt

from sympy import ones

from .quarter_shell import _vector, channels


def realize(n, k):
    """A square quarter-turn schedule with prescribed even support size."""
    if type(n) is not int or type(k) is not int or not 2 <= k <= n or k % 2:
        raise ValueError("Expected even k with 2 <= k <= n")

    def turn(i, j):
        if i == j or (j >= k and i == 0):
            return 0
        if i >= k or (j < k and i < j):
            return 1
        return 3

    return tuple(tuple(turn(i, j) for j in range(n)) for i in range(n))


def _support(a, b):
    if a.rows != a.cols or abs(a.det()) != 1 or abs(b.det()) != 1:
        raise ValueError("Expected a square schedule with unimodular channels")
    selector = ones(1, a.rows) * a.inv()
    indices = tuple(i for i, t in enumerate(selector) if t % 2)
    if not indices or len(indices) % 2:
        raise ArithmeticError("Invalid parity selector")
    return indices


def support(phases):
    """Zero-based reading positions selecting the common parity bit."""
    return _support(*channels(phases))


def attainable(phases, readings):
    """Test the binary image law, with no dense Smith decomposition."""
    a, b = channels(phases)
    selected = _support(a, b)
    pairs = tuple(_vector(p, 2) for p in readings)
    if len(pairs) != a.rows:
        raise ValueError("Expected one pair per sample")
    bit = sum(pairs[i][0] for i in selected) % 2
    return all((x-y) % 2 == bit for x, y in pairs)


def _mul(a, b, bound):
    c = Counter()
    for i, u in a.items():
        for j, v in b.items():
            if i+j <= bound:
                c[i+j] += u*v
    return c


def record_counts(phases, bound):
    """Count attainable records by squared norm using two parity states.

    In selected positions the same-parity factor has even or odd
    contributions. Track the parity of the number of odd choices.
    Opposite parities give one mixed factor for every coordinate.
    """
    a, b = channels(phases)
    n = a.rows
    if type(bound) is not int or not 0 <= bound <= 256 or n > 64:
        raise ValueError("Expected at most 64 readings and integer bound 0 to 256")
    k = len(_support(a, b))
    even = Counter({0: 1})
    odd = Counter()
    for j in range(1, isqrt(bound)+1):
        (odd if j % 2 else even)[j*j] = 2
    ee, oo = _mul(even, even, bound), _mul(odd, odd, bound)
    mixed = _mul(even, odd, bound)
    same, other = Counter({0: 1}), Counter()
    for _ in range(k):
        same, other = (_mul(same, ee, bound) + _mul(other, oo, bound),
                       _mul(other, ee, bound) + _mul(same, oo, bound))
    for _ in range(n-k):
        same = _mul(same, ee+oo, bound)
    opposite = Counter({0: 1 << (n-1)})
    for _ in range(n):
        opposite = _mul(opposite, mixed, bound)
    return dict(sorted((same+opposite).items()))


def main():
    for k in (2, 4):
        phases = realize(4, k)
        print("selected", support(phases), "record shells", record_counts(phases, 10))


if __name__ == "__main__":
    main()
