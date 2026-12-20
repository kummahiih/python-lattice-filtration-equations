"""Reproduce the 150-level minor table and check the small-radius example.

Run python -I -S -B certificate.py with Python 3.10 or later. This check is
independent of check_optional.py. It counts subsets by their occupied gaps
and expands determinants by permutations, without Gaussian elimination.
"""
from itertools import permutations
from math import isqrt, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def count_first_words(v, a):
    """Count first-word supports satisfying separation and six sign changes.

    A gap between successive V sites contributes two sign changes precisely
    when one or more U sites are occupied in its interior. For m eligible
    U sites the gap contributes the counting polynomial 1 + (2^m - 1) z.
    Multiply over lifted gaps, including the closing gap. The nearest V on
    either side suffices for separation from every V site on the circle.
    """
    coefficients = [1]
    for x, y in zip(v, v[1:] + (v[0] + 150,)):
        m = sum(i % 6 == 3 for i in range(x + 2*a + 1, y - 2*a))
        coefficients = [c + (2**m - 1)*d for c, d in
                        zip(coefficients + [0], [0] + coefficients)]
    return sum(coefficients[3:])


def candidates():
    """Enumerate V masks. All conditions here are necessary tests only."""
    pool = [i for i in range(150) if i % 30 in (5, 25)]
    result = {}
    for mask in range(1, 1 << len(pool)):
        v = tuple(x for j, x in enumerate(pool) if mask & (1 << j))
        if any((x + 10) % 150 in v for x in v):
            continue
        counts = tuple(count_first_words(v, a) for a in (7, 8, 9))
        if any(counts):
            result[v] = counts
    return result


def check_reduction():
    """The primitive 150th root maps to 6 in the prime field F_151."""
    check(all(151 % k for k in range(2, isqrt(151) + 1)), "primality")
    check(pow(6, 150, 151) == 1 and
          all(pow(6, 150 // p, 151) != 1 for p in (2, 3, 5)), "order")
    # Phi_150(X) = Phi_30(X^5) = Phi_15(-X^5).
    x = 6**5
    check((x**8 + x**7 - x**5 - x**4 - x**3 + x + 1) % 151 == 0,
          "cyclotomic relation")


def determinant(v, rows):
    """Leibniz expansion. Input columns are sorted by site."""
    check(len(v) == len(rows), "square minor")
    total = 0
    for cols in permutations(v):
        inversions = sum(x > y for i, x in enumerate(cols) for y in cols[i+1:])
        total += (-1)**inversions * prod(pow(6, d*x % 150, 151)
                                        for x, d in zip(cols, rows))
    return total % 151


def table():
    check_reduction()
    counts = candidates()
    totals = tuple(sum(col) for col in zip(*counts.values()))
    check(totals == (4725, 465, 465), "candidate pair totals")
    print("N=150, B=1, L=5. Counts of U supports passing necessary tests only.")
    print("Rows d as listed, columns x in increasing order. Entry 6^(d*x) mod 151.")
    print("t    V sites x         A=7  A=8  A=9   rows d        det mod 151")
    bases = [(5, 55, 95), (5, 55, 115), (5, 25, 65, 115)]
    for base in bases:
        rows = (-2, -1, 1, 2)[:len(base)]
        for t in range(5):
            v = tuple(sorted((x + 30*t) % 150 for x in base))
            check(v in counts, ("missing or repeated support", v))
            c = counts.pop(v)
            expected = (465, 45, 45) if len(v) == 3 else (15, 3, 3)
            check(c == expected, ("candidate counts", v, c))
            det = determinant(v, rows)
            check(det != 0, ("zero minor", v, rows))
            sites = ",".join(map(str, v))
            ds = ",".join(map(str, rows))
            print(f"{t}    {sites:16} {c[0]:4} {c[1]:4} {c[2]:4}   {ds:12} {det:6}")
    check(not counts, "unlisted supports")
    print("Total U,V pairs      %4d %4d %4d" % totals)
    print("All 15 V supports have a nonzero maximal minor.")
    print("Thus the complex moment matrix has full column rank in every case.")
    print("Only the matrix entries were reduced. No unknown masses were reduced.")


def small_radius():
    """Check all four ordered word comparisons at A=B=1 and L=3.

    Each amplitude is 1/sqrt(3). At h = 0 and d nonzero the powers sum
    to a common phase times 1 + zeta_3 + zeta_3^2. The coset test below
    checks exactly that property. Every other required zero is an empty sum.
    """
    u = (21, 51, 81)
    v = (5, 35, 65)
    check(all(x % 6 == 3 for x in u) and all(x % 30 == 5 for x in v),
          "site classes")
    zeros = 0
    for f in (u, v):
        for g in (u, v):
            for h in range(-2, 3):
                for d in range(-2, 3):
                    powers = sorted((x*d) % 90 for x in f if (x + h) % 90 in g)
                    if f == g and h == d == 0:
                        check(powers == [0, 0, 0], "normalization")
                        continue
                    if powers:
                        check(powers == [powers[0] + 30*t for t in range(3)],
                              ("nonzero overlap", f, g, h, d))
                    zeros += 1
    check(zeros == 98, "comparison count")
    print()
    print("N=90, A=B=1, L=3. Uniform U on 21,51,81 and V on 5,35,65.")
    print("All 98 required zeros for orthogonal error images and both norms passed.")
    print("Here L=3 < 4B+2=6. The position-radius hypothesis is essential.")


if __name__ == "__main__":
    table()
    small_radius()
