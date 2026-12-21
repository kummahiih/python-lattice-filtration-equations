"""Numerical illustrations for Sections 4.1 and 5.2 of Moving sieve boundaries.

Run with Python 3.10+ and its standard library. The ordinate below is supplied,
not found by this program. These floating-point examples are not proofs.
No network, files or random samples are needed.
"""

from cmath import exp
from math import fsum, isclose, log, sin, sqrt

FIRST_ORDINATE = 14.134725141734695


def occupied_cells(N):
    """Combine adjacent occupied bins, preserving their integer endpoints."""
    if N < 3:
        raise ValueError("N must be at least three")
    cells = []
    for n in range(3, N + 1, 2):
        if (N // n) % 2:
            if cells and cells[-1][1] == n - 1:
                cells[-1] = (cells[-1][0], n + 1)
            else:
                cells.append((n - 1, n + 1))
    return cells


def root_transform(N, t, cells):
    """Integrate the square root of the histogram density on the log axis."""
    s = 0.5 + 1j * t
    mass = sum(b - a for a, b in cells) / N
    terms = [exp(s * log(b / N)) - exp(s * log(a / N)) for a, b in cells]
    total = complex(fsum(v.real for v in terms), fsum(v.imag for v in terms))
    return total / (s * sqrt(mass))


def bit_energy(X, T):
    """Include both one-sided window traces and every same-row cross term."""
    interior = endpoints = 0
    contributions = []
    for n in range(3, 2 * X, 2):
        jumps = []
        if (X // n) % 2:
            jumps.append((0.0, 1))
            endpoints += 1
        for k in range(X // n + 1, (2 * X - 1) // n + 1):
            jumps.append((log(k * n / X), 1 if k % 2 else -1))
            interior += 1
        if ((2 * X - 1) // n) % 2:
            jumps.append((log(2), -1))
            endpoints += 1
        contributions.append(T * len(jumps))
        for j, (v, d) in enumerate(jumps):
            for u, c in jumps[:j]:
                contributions.append(2 * c * d * sin(T * (v - u)) / (v - u))
    return interior, endpoints, (2 / X) * fsum(contributions)


def main():
    # Compare combined intervals with direct one-bin integration, including odd N.
    for N in range(3, 65):
        cells = occupied_cells(N)
        direct = [(n - 1, n + 1) for n in range(3, N + 1, 2)
                  if ((N // n + 1) // 2 - (N // n) // 2) == 1]
        for t in (0.0, 2.0, FIRST_ORDINATE):
            if abs(root_transform(N, t, cells) - root_transform(N, t, direct)) > 1e-12:
                raise ArithmeticError("Merged and separate cells disagree")
    for t in (0.0, 2.0, FIRST_ORDINATE):
        s = 0.5 + 1j * t
        exact = sqrt(2) * (1 - 2**(-s)) / s
        if abs(root_transform(12, t, occupied_cells(12)) - exact) > 1e-12:
            raise ArithmeticError("Closed form at N=12 failed")
    print("Histogram magnitudes at a supplied zeta ordinate")
    table = {12: 0.167826, 1200: 0.033313, 12000: 0.010844,
             120000: 0.001271, 1200000: 0.000498}
    for N, rounded in table.items():
        cells = occupied_cells(N)
        value = abs(root_transform(N, FIRST_ORDINATE, cells))
        if not isclose(value, rounded, abs_tol=5e-7, rel_tol=0):
            raise ArithmeticError("Rounded histogram table disagrees")
        print(f"N={N:7d}  |A_N|={value:.9f}")
    # Reference values from independent integration on each graph-size interval.
    print("Full bit energy with X=12")
    for T, expected in ((2, 0.6639043522), (4, 4.4534583027), (16, 55.5378655471)):
        interior, endpoints, energy = bit_energy(12, T)
        if (interior, endpoints) != (15, 11) or not isclose(
                energy, expected, abs_tol=1e-9, rel_tol=0):
            raise ArithmeticError("Window energy check failed")
        print(f"T={T:2d}  interior={interior}  endpoints={endpoints}  E_b={energy:.10f}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
