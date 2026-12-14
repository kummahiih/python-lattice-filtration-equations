"""CLVII. The finite Fourier square for singleton N and T over F_3.

Pairs (a,b) denote a+b*omega for the positive cube root, omega^2+omega+1=0.
Matrices have ordinary row order. Plane weights are integers, with c=1.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from .level_geometry import LevelStructure
from .saturated_agreement import integral_kernel
from .transformations import Lattice, identity_matrix
from .weighted_kernels import MeasuredSet, WeightedKernel


POINTS = tuple(product(range(3), repeat=2))
_PAIRS = tuple(combinations(range(4), 2))


def _matrix(rows, m, n):
    rows = tuple(tuple(row) for row in rows)
    if len(rows) != m or any(len(row) != n for row in rows):
        raise ValueError(f"Expected {m} rows of length {n}")
    if any(type(x) is not int or x not in range(3) for row in rows for x in row):
        raise ValueError("Expected residues 0, 1 or 2")
    return rows


def _minors(u, v):
    return tuple((u[i]*v[j] - u[j]*v[i]) % 3 for i, j in _PAIRS)


def _oriented(wedge):
    lead = next((x for x in wedge if x), 0)
    if not lead:
        return 0, None
    # Every unit is its own inverse in F_3.
    return (1 if lead == 1 else -1), tuple(lead*x % 3 for x in wedge)


def left_plane(x):
    """Sign and normalized complementary minors of a 2 by 4 row frame."""
    a, b, c, d, e, f = _minors(*_matrix(x, 2, 4))
    return _oriented((f, -e % 3, d, c, -b % 3, a))


def right_plane(y):
    """Sign and normalized minors of a 4 by 2 column frame."""
    return _oriented(_minors(*zip(*_matrix(y, 4, 2))))


@lru_cache(maxsize=1)
def plane_keys():
    """Enumerate the planes by dropping orientation and repeated bases."""
    keys = set()
    for u in product(range(3), repeat=4):
        for v in product(range(3), repeat=4):
            sign, key = _oriented(_minors(u, v))
            if sign:
                keys.add(key)
    return tuple(sorted(keys))


def graph_plane(y):
    """The oriented plane visited by the compact frequency y."""
    return right_plane((y, (1, 0), (0, 1), (0, 0)))


def _conjugates(datum):
    values = tuple(tuple(z) for z in datum)
    if (len(values) != 9 or any(len(z) != 2 for z in values)
            or any(type(x) is not int for z in values for x in z)):
        raise ValueError("Expected nine pairs of integer coefficients in POINTS order")
    return {r: (a-b, -b) for r, (a, b) in zip(POINTS, values)}


def _rotate(z, power):
    a, b = z
    return ((a, b), (-b, a-b), (b-a, -a))[power % 3]


def _accumulate(table, oriented, z):
    sign, key = oriented
    if sign:
        a, b = table[key]
        table[key] = (a + sign*z[0], b + sign*z[1])


def next_frequencies(datum):
    """Direct transform of conjugated nextDatum, keyed by the two rows of x.

    The 81 possible nonzero terms encode the last row (0,1) implicitly.
    No orthogonality or Gauss-sum shortcut is used.
    """
    return _next_frequencies(_conjugates(datum))


def _next_frequencies(p):
    support = [(i, j, s, t, p[-i % 3, -j % 3])
               for i, j in POINTS for s, t in POINTS]
    result = {}
    for a, b, u, c, d, v in product(range(3), repeat=6):
        one = omega = 0
        for i, j, s, t, z in support:
            alpha, beta = _rotate(z, a*i + b*j + c*s + d*t + v)
            one += alpha
            omega += beta
        if one % 9 or omega % 9:
            raise ArithmeticError("Nonintegral Fourier coefficient after averaging")
        result[(a, b, u), (c, d, v)] = (one//9, omega//9)
    return result


def square_coefficients(datum):
    """Return compact and raw expanded sums for each unit plane weight.

    The two dictionaries can be paired with different weight vectors to
    test the Fourier identity without assuming the full matched-test law.
    """
    p = _conjugates(datum)
    compact = dict.fromkeys(plane_keys(), (0, 0))
    expanded = compact.copy()
    for a, b in POINTS:
        frame = graph_plane((a, b))
        for (i, j), z in p.items():
            _accumulate(compact, frame, _rotate(z, a*i + b*j))
    for (top, bottom), z in _next_frequencies(p).items():
        _accumulate(expanded, left_plane(((1, *top), (0, *bottom))), z)
    return compact, expanded


def normalization():
    """Multiplication by -G/9 on the coefficient lattice tensored with Q."""
    e = MeasuredSet("Eisenstein coefficients", ("one", "omega"), (1, 1))
    return WeightedKernel(e, e, ((Fraction(-1, 9), Fraction(2, 9)),
                                 (Fraction(-2, 9), Fraction(1, 9))))


@lru_cache(maxsize=1)
def probe_matrices():
    """Two 18 by 9 matrices on signed graph values h, ordered by POINTS.

    Each pair of rows evaluates one real point datum. All Eisenstein data
    follow by conjugate linearity. Columns remove the frame orientation.
    """
    graphs = tuple(map(graph_plane, POINTS))
    compact, expanded = [], []
    for r in POINTS:
        datum = tuple((int(r == s), 0) for s in POINTS)
        for sums, rows in zip(square_coefficients(datum), (compact, expanded)):
            for k in range(2):
                rows.append(tuple(sign*sums[key][k] for sign, key in graphs))
    return tuple(compact), tuple(expanded)


def probe_level(modulus, *, expanded=False):
    """Largest integral h giving zero on every point datum modulo modulus.

    Project the lifted integer kernel to the nine input coordinates. Check
    inclusion by substitution and maximality via the independent Smith index.
    """
    if type(modulus) is not int or modulus < 2 or type(expanded) is not bool:
        raise ValueError("Expected modulus at least two and a Boolean selector")
    rows = probe_matrices()[int(expanded)]
    lifted = tuple(row + tuple(-modulus if i == j else 0 for j in range(18))
                   for i, row in enumerate(rows))
    basis = integral_kernel(lifted, 27).columns[:9]
    level = LevelStructure(Lattice("graph values", identity_matrix(9)), basis)
    diagonal = smith_normal_form(Matrix(rows), domain=ZZ).diagonal()
    index = prod(modulus // gcd(modulus, int(d)) for d in diagonal)
    if (level.order != index or any(x % modulus for x in Matrix(rows)*Matrix(level.kernel))):
        raise ArithmeticError("Inconsistent congruence lattice")
    return level


def main():
    datum = tuple((1, 1) if r == (1, 0) else (0, 0) for r in POINTS)
    compact, expanded = square_coefficients(datum)
    _, key = graph_plane((1, 0))
    print("Planes and graph planes", len(compact), len(POINTS))
    print("Compact and expanded", compact[key], expanded[key])
    print("Normalization index", normalization().integral_source().index)
    for m in (3, 9, 27):
        print("Modulus and probe indices", m, probe_level(m).order,
              probe_level(m, expanded=True).order)


if __name__ == "__main__":
    main()
