"""Exact dominance and dual pairing controls for the minimal component."""
from itertools import accumulate


def strictly_below(lower, upper):
    lower, upper = tuple(lower), tuple(upper)
    if (not lower or len(lower) != len(upper)
            or any(type(x) is not int or x < 0 for x in lower + upper)
            or tuple(sorted(lower, reverse=True)) != lower
            or tuple(sorted(upper, reverse=True)) != upper
            or sum(lower) != sum(upper)):
        raise ValueError("Expected two nonincreasing weights of the same size")
    return lower != upper and all(a <= b for a, b in zip(accumulate(lower), accumulate(upper)))


def opposite_exponent_contributions(left, dual):
    """The integer exponent pairs that can contribute to invariant evaluation."""
    left, dual = frozenset(left), frozenset(dual)
    return tuple(sorted((a, -a) for a in left if -a in dual))


def main():
    print(strictly_below((3, 1), (4, 0)))
    print(opposite_exponent_contributions((-2, 1), (2, 3)))


if __name__ == "__main__":
    main()
