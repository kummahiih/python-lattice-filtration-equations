"""CLXXXIV. Reconstruct port lattices from deleted walk determinants.

All principal submatrices keep the original probabilities. The input to
reconstruction consists of labelled degree totals and the z^2 coefficients
of det(I-zP) after zero, one or two deletions. The small graph convention
is the one from port_lattices.
"""
from fractions import Fraction as F
from ._rational import native_rational
from itertools import combinations
from math import isqrt, prod

from sympy import diag, eye

from .filtration import canonical_filtration
from .port_lattices import _indices, _laplacian, port_lattice


def transition(n, edges):
    """Integer undirected edge triples, summing parallel conductances."""
    if type(n) is not int or not 2 <= n <= 32:
        raise ValueError("Expected 2 to 32 vertices")
    lap = _laplacian(n, edges)
    return eye(n) - diag(*lap.diagonal()).inv()*lap


def denominator(p, removed=()):
    """Coefficients of det(I-zQ), lowest power first, padded through dim Q."""
    gone = _indices(removed, p.rows)
    keep = [i for i in range(p.rows) if i not in gone]
    # Reverse the powers, not the list, of the monic characteristic polynomial.
    return tuple(map(F, p.extract(keep, keep).charpoly().all_coeffs()))


def returns(p, i, steps):
    """Compute return probabilities by formal division of two determinants."""
    if type(steps) is not int or steps < 0:
        raise ValueError("Nonnegative integer step count required")
    top, bottom = denominator(p, (i,)), denominator(p)
    out = []
    for t in range(steps+1):
        value = top[t] if t < len(top) else F(0)
        out.append(value - sum(bottom[j]*out[t-j]
                               for j in range(1, min(t+1, len(bottom)))))
    return tuple(out)


def quadratic_data(p):
    """Quadratic coefficients for the whole graph and all singles and pairs."""
    def coefficient(s):
        values = denominator(p, s)
        return values[2] if len(values) >= 3 else F(0)
    return {s: coefficient(s) for k in range(3) for s in combinations(range(p.rows), k)}


def reconstruct(degrees, data, ports):
    """Recover a loop-free integer network and its integral harmonic domain.

    Keys are sorted tuples of deleted vertices. Check internal consistency
    rather than treating an arbitrary list of rational numbers as determinants.
    """
    d = tuple(degrees)
    n = len(d)
    if not 2 <= n <= 32 or any(type(v) is not int or v <= 0 for v in d):
        raise ValueError("Expected positive integer degrees on 2 to 32 vertices")
    keys = [s for k in range(3) for s in combinations(range(n), k)]
    if not isinstance(data, dict) or set(data) != set(keys) or any(
        type(s) is not tuple or any(type(i) is not int for i in s)
        or type(v) not in (int, F) for s, v in data.items()
    ):
        raise ValueError("Expected exact coefficients for all labelled deletions")

    data = {key: native_rational(value) for key, value in data.items()}
    edges = []
    for i, j in combinations(range(n), 2):
        square = d[i]*d[j]*(data[i,] + data[j,] - data[()] - data[i, j])
        if square < 0 or square.denominator != 1 or isqrt(square.numerator)**2 != square:
            raise ValueError("Invalid squared conductance")
        if square:
            edges.append((i, j, isqrt(square.numerator)))
    result = port_lattice(n, ports, edges)
    order = result.ports + result.interior
    if any(result.laplacian[k][k] != d[i] for k, i in enumerate(order)):
        raise ValueError("Inconsistent degrees")
    # Independent replay using the sum over surviving unordered pairs.
    terms = [(i, j, F(w*w, d[i]*d[j])) for i, j, w in edges]
    for s, value in data.items():
        if value != -sum(v for i, j, v in terms if i not in s and j not in s):
            raise ValueError("Inconsistent deletion coefficients")

    # Hitting probabilities for the killed interior chain.
    p = transition(n, edges)
    q = p.extract(result.interior, result.interior)
    hit = (eye(q.rows)-q).inv()*p.extract(result.interior, result.ports)
    if (tuple(tuple(map(F, row)) for row in hit.tolist()) != result.extension
            or prod(d[i] for i in result.interior)*sum(denominator(p, result.ports))
            != result.determinant):
        raise ArithmeticError("Hitting matrix or grounded determinant mismatch")
    return result


SQUARE = tuple((i, (i+1) % 4, 1) for i in range(4))


def square_flag(ports):
    """Return port index, first ambient generator and squared quotient lengths."""
    port = reconstruct((2,)*4, quadratic_data(transition(4, SQUARE)), ports)
    j = port.harmonic_map()
    if any(a.denominator != 1 for row in j.source.gram for a in row):
        raise ArithmeticError("Nonintegral vertex Gram")
    stages = canonical_filtration(tuple(tuple(int(a) for a in row) for row in j.source.gram))
    u, v = stages[1].basis[0]
    state = tuple(int(a*u+b*v) for a, b in j.matrix)
    return port.index, state, tuple(s.quotient_det_squared for s in stages[1:])


def main():
    from .walker_observations import main as observations
    p = transition(4, SQUARE)
    print("Square, reciprocal zeta coefficients", denominator(p))
    print("Returns at vertex 0", returns(p, 0, 4))
    for ports in ((0, 2), (0, 1)):
        print("Ports, then index, first direction and squared lengths", ports, square_flag(ports))
    observations()


if __name__ == "__main__":
    main()
