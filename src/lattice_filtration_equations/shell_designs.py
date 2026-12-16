"""CLXXXII. Fewest paired quarter-turn readings for a single substitution.

For n >= 4 a basis of the left kernel of each channel has two rows.
Its columns must have pairwise distinct directions. The three
extensions below add integer affine families of such columns.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm

from sympy import Matrix, eye

from .quarter_shell import channels
from .shell_correction import pair_excess


# Each digit is one quarter turn. The keys count readings, not axes.
_SEEDS = {
    6: ("0001", "0210", "0122", "1011", "1103", "1330"),
    7: ("23333", "01030", "21310", "13220", "00120", "10333", "30203"),
    8: ("011020", "101221", "103302", "100230", "013120", "102100",
        "100333", "011331"),
    9: ("1022133", "0130330", "1033012", "1033231", "1020300",
        "0103101", "0101310", "0111012", "1021222"),
    10: ("01333121", "10222120", "10330010", "10022011", "10030022",
         "10021033", "10103211", "01021102", "01231010", "10111322"),
}

# Each digit selects a whole triple for one seed row. The first
# instruction supplies the intercept, the second the repeated increment.
_TRIPLES = ("013", "301", "130", "031", "103", "310")
_RULES = {8: ("32134510", "34141025"),
          9: ("003504135", "050124124"),
          10: ("0250531524", "1415032521")}


def _digits(rows):
    return tuple(tuple(map(int, row)) for row in rows)


def _extend(rows, seed):
    m = len(rows)
    new = [_TRIPLES[int(d)] for d in _RULES[seed][int(m > seed)]]
    if m > seed:
        new += ["000"]*(m-seed-3) + ["103", "013", "002"]
    return ([row+tail for row, tail in zip(rows, new)]
            + ["1"*(m-2)+tail for tail in ("011", "101", "110")])


def shortest(n):
    """Minimum length for unique correction. Retained indices may vary."""
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive dimension")
    if n == 1:
        return _digits(("0",)*3 + ("1",)*3)
    if n == 2:
        return _digits(("01", "01", "00", "10", "10", "11"))
    if n == 3:
        # The least-index construction also fits in six rows.
        return _digits(("010", "101", "110", "100", "013", "003"))
    m = n+2
    seed = m if m < 8 else 8+(m-8) % 3
    rows = _SEEDS[seed]
    while len(rows) < m:
        rows = _extend(rows, seed)
    return _digits(rows)


def _det(v, w):
    return v[0]*w[1] - v[1]*w[0]


def _directions(h):
    return tuple(tuple(int(x) for x in col) for col in h.T.tolist())


def _check_lines(old, start, step):
    """Three finite tests cover all nonnegative integer parameters."""
    if not all(_det(v, w) for v, w in combinations(old, 2)):
        return False
    for p, q in zip(start, step):
        if not _det(p, q):
            return False
        for v in old:
            a, b = _det(p, v), _det(q, v)
            if not a or (a*b < 0 and a % b == 0):
                return False
    for (p, q), (r, s) in combinations(zip(start, step), 2):
        a = _det(p, r)
        if not a or any(a*x < 0 for x in (_det(q, r), _det(p, s), _det(q, s))):
            return False
    return True


def family_certificate(seed, imaginary):
    """Return old labels and the three intercepts and steps, or fail.

    The two short seeds do not extend. Either channel is checked
    using its exact first square block and its own left relations.
    """
    if type(seed) is not int or seed not in _SEEDS or type(imaginary) is not bool:
        raise ValueError("Expected a seed length from 6 to 10 and a Boolean channel")
    block = channels(_digits(_SEEDS[seed]))[int(imaginary)]
    base = block[:-2, :]
    left = (-block[-2:, :]*base.inv()).row_join(eye(2))
    h = lcm(*(x.q for x in left))*left
    if not (h*block).is_zero_matrix:
        raise ArithmeticError("Invalid left relations")
    families = []
    for rule in _RULES.get(seed, ()):
        x, y = channels(_digits(_TRIPLES[int(d)] for d in rule))
        if not (y*Matrix.ones(3, 1)).is_zero_matrix:
            raise ArithmeticError("Nonzero imaginary row sum")
        triple = h*(y if imaginary else -x)
        if not (triple*Matrix.ones(3, 1)).is_zero_matrix:
            raise ArithmeticError("Invalid triple sum")
        families.append(_directions(triple))
    start, step = families if families else ((), ())
    labels = _directions(h)
    if not _check_lines(labels, start, step):
        raise ArithmeticError("Missing proof of distinct directions")
    return labels, start, step


def _minor_profiles(supports):
    """Absolute four-row determinants in the same row order for both blocks."""
    options = []
    for i, j, k in supports:
        columns = []
        for u, v in product((-1, 1), repeat=2):
            c = [0]*6
            c[i], c[j], c[k] = 1, u, v
            columns.append(c)
        options.append(columns)

    def wedge(x, y):
        return {(i, j): x[i]*y[j]-x[j]*y[i] for i, j in combinations(range(6), 2)}

    out = Counter()
    for x, y, z, w in product(*options):
        a, b = wedge(x, y), wedge(z, w)
        profile = []
        for i, j, k, l in combinations(range(6), 4):
            value = (a[i, j]*b[k, l] - a[i, k]*b[j, l] + a[i, l]*b[j, k]
                     + a[j, k]*b[i, l] - a[j, l]*b[i, k] + a[k, l]*b[i, j])
            if not value:
                break
            profile.append(abs(value))
        else:
            out[tuple(profile)] += 1
    return out


def four_axis_profiles():
    """Exhaust six readings, modulo axis order and column signs.

    Sample positions stay labelled. Grouping by their permutations
    only accelerates the count, since we restore each orbit size.
    """
    triples = combinations(range(6), 3)
    remaining = set(combinations(triples, 4))
    total = Counter()
    shapes = 0
    while remaining:
        t = min(remaining)
        orbit = {tuple(sorted(tuple(sorted(p[k] for k in g)) for g in t))
                 for p in permutations(range(6))}
        remaining.difference_update(orbit)
        shapes += 1
        a = _minor_profiles(t)
        b = _minor_profiles([sorted(set(range(6))-set(g)) for g in t])
        for u, v in product(a, b):
            costs = tuple(sorted(x*y for x, y in zip(u, v)))
            total[costs] += len(orbit)*a[u]*b[v]
    return shapes, dict(total)


def main():
    for seed in _SEEDS:
        for imaginary in (False, True):
            family_certificate(seed, imaginary)
    for n in range(1, 10):
        phases = shortest(n)
        costs = pair_excess(phases)
        print(n, len(phases), len(costs), max(costs.values()))


if __name__ == "__main__":
    main()
