"""CXCI. Numerical illustration of the five-period code in Section 10.

The two exact checks in paper/quantum-sieve/ use integer arithmetic.
This module evaluates the amplitudes and overlaps for display.
"""
from cmath import exp
from math import fsum, pi, prod, sin, sqrt

LEVELS = 150
SITES = (5, 27, 55, 75, 95, 123)  # V, U, V, U, V, U around the circle


def five_period_words() -> tuple[dict[int, float], dict[int, float]]:
    """Return separately normalized U and V from the interpolation weights."""
    masses = {
        x: 1 / prod(abs(sin(pi * (x - y) / LEVELS)) for y in SITES if y != x)
        for x in SITES
    }

    def word(sites):
        norm = fsum(masses[x] for x in sites)
        return {x: sqrt(masses[x] / norm) for x in sites}

    return word(SITES[1::2]), word(SITES[::2])


def phase_moment(word: dict[int, float], d: int) -> complex:
    """Overlap of a word with the same word after d phase steps."""
    return sum(abs(a)**2 * exp(2j * pi * d * x / LEVELS) for x, a in word.items())


def main() -> None:
    u, v = five_period_words()
    for name, word in (("U", u), ("V", v)):
        print(name, " ".join(f"{x}: {a:.6f}" for x, a in word.items()))
    print("Phase difference    |U overlap|   |V overlap|   |difference|")
    for d in range(3):
        a, b = phase_moment(u, d), phase_moment(v, d)
        print(f"{d:16} {abs(a):14.6f} {abs(b):13.6f} {abs(a-b):14.2e}")


if __name__ == "__main__":
    main()
