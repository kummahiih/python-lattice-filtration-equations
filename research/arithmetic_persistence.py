"""CCXXIX §§5–6. Run with python research/arithmetic_persistence.py.

Exploratory counts for a prime p and supplied internal flags. An endpoint
(D, r) represents log2(D)/(2r) for positive rational squared covolume D.
Raising D to a power and multiplying r by that power preserves the slope.
Each history lists (first, last) endpoints at every local drop count.
"""
from fractions import Fraction
from itertools import product
from math import prod


def word_weight(p, ranks, passes=lambda h: True):
    """Total multiplicity of words passing at every prefix, including zero."""
    ranks = tuple(ranks)
    weight = {}
    # Lexicographic order also visits every predecessor before its child.
    for h in product(*(range(n + 1) for n in ranks)):
        if not passes(h):
            weight[h] = 0
            continue
        total = int(not any(h))
        later = 0
        for j in reversed(range(len(ranks))):
            if h[j]:
                previous = h[:j] + (h[j] - 1,) + h[j+1:]
                total += p**later * weight[previous]
            later += ranks[j] - h[j]
        weight[h] = total
    return weight[ranks]


def fixed_count(p, histories):
    """Count complete flags inducing this particular tuple of internal flags."""
    def passes(h):
        for i in range(len(h) - 1):
            a, r = histories[i][h[i]][1]
            b, s = histories[i+1][h[i+1]][0]
            if a**s >= b**r:
                return False
        return True

    return word_weight(p, tuple(len(row) - 1 for row in histories), passes)


def means(p, n, slope):
    """Replace both endpoints by the mean at each step of a rank-n grade."""
    d, r = slope
    return tuple(((d**n * p**(2*h*r), n*r),) * 2 for h in range(n + 1))


def normalization(p, ranks):
    """Check the Gaussian multinomial and the single reverse word."""
    def flags(n):
        return prod((p**j - 1) // (p - 1) for j in range(1, n + 1))

    def reverse(h):
        return all(not h[i] or h[i+1] == ranks[i+1] for i in range(len(h) - 1))

    g = word_weight(p, ranks)
    if g * prod(map(flags, ranks)) != flags(sum(ranks)) or word_weight(p, ranks, reverse) != 1:
        raise ArithmeticError("Incorrect word multiplicities")
    return g


def direct_flags(a, b):
    """Independent F₂³ check for the two planes with Gram [[a,b],[b,a]]."""
    det = a*a - b*b

    def survives(space):
        # Low two bits encode the plane. The high bit gives its quotient.
        index = 4 // sum(v < 4 for v in space)
        scale = 1 if any(v >= 4 for v in space) else 2
        # In both forms G >= I and 2e₁ costs at most 8, so this box suffices.
        shortest = min(a*(x*x+y*y) + 2*b*x*y
                       for x, y in product(range(-2, 3), repeat=2)
                       if (x or y) and (x % 2 + 2*(y % 2)) in space)
        # In the normalized plane the area is index and the squared minimum
        # is shortest/sqrt(det). Compare fourth powers for both end secants.
        return max(index**2, Fraction(index**4 * det, shortest**2)) < 8 * scale**4

    passed = total = 0
    for normal in range(1, 8):
        plane = {v for v in range(8) if (normal & v).bit_count() % 2 == 0}
        for vector in plane - {0}:
            total += 1
            passed += survives(plane) and survives({0, vector})
    return passed, total


def main():
    normalization(3, (1, 2, 3))
    # At exact equality all three lines must drop in reverse order.
    if fixed_count(3, tuple(means(3, 1, (9**i, 1)) for i in range(3))) != 1:
        raise ArithmeticError("A tied boundary passed")
    g = normalization(2, (2, 1))
    plane = means(2, 2, (1, 2))
    line = means(2, 1, (8, 2))  # slope 3/4
    upper = Fraction(fixed_count(2, (plane, line)), g)
    # Single-drop plane histories from §6. The triangle has squared
    # minimum 2/sqrt(3) and complementary squared length 2*sqrt(3).
    split = ((1, 1), (4, 1))
    triangle = ((Fraction(4, 3), 2), (12, 2))
    for name, gram, middle, expected in (
        ("square", (1, 0), (split, split, plane[1]), 5),
        ("triangle", (2, 1), (triangle,) * 3, 3),
    ):
        passed = sum(fixed_count(2, ((plane[0], state, plane[2]), line)) for state in middle)
        total = g * len(middle)
        if ((passed, total) != direct_flags(*gram)
                or (passed, total, upper) != (expected, 21, Fraction(3, 7))):
            raise ArithmeticError(f"Failed flag count for {name}")
        print(f"{name}   {passed}/{total} flags   reverse {Fraction(1, g)}   mean {upper}")


if __name__ == "__main__":
    main()
