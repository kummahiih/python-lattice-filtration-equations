"""XLVI: an exact cyclotomic rank-one example and trichotomy checks."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction, native_rational

from .degree_laws import index_identity
from .slope_module_bridge import coordinate_closure
from .transformations import Lattice, LatticeMap


def compare_normalized_det(det_sq, rank, threshold_power, a):
    """Compare det^(1/rank) to a positive threshold with lambda^(2*a) supplied."""
    if type(rank) is not int or rank < 1 or type(a) is not int or a < 1:
        raise ValueError("Expected positive integral rank and exponent")
    det_sq, threshold_power = map(native_rational, (det_sq, threshold_power))
    if any(type(x) not in (int, F) or x <= 0 for x in (det_sq, threshold_power)):
        raise ValueError("Expected positive exact determinant and threshold powers")
    left, right = native_fraction(det_sq)**a, native_fraction(threshold_power)**rank
    return (left > right) - (left < right)


@dataclass(frozen=True)
class ModuleLineWitness:
    axes: tuple
    saturated_det_sq: F
    cyclic_det_sq: F
    index: int
    vector_norm_sq: F
    hadamard_bound_sq: F


def degree_four_line(multiplier=2, skew=True):
    """Rank one over Z[zeta_8], equipped with an exact invariant Gram."""
    if type(multiplier) is not int or multiplier == 0:
        raise ValueError("Expected a nonzero integral multiplier")
    n = 4
    P = tuple(tuple(int(i == j+1) - int(i == 0 and j == n-1)
                    for j in range(n)) for i in range(n))
    gram = tuple(tuple(3*int(i == j) + (P[i][j] + P[j][i] if skew else 0)
                       for j in range(n)) for i in range(n))
    M = Lattice("M", gram)
    act = LatticeMap(M, M, P)
    p2 = act.then(act)
    neg_one = tuple(tuple(-int(i == j) for j in range(n)) for i in range(n))
    if not act.is_isometric_isomorphism or p2.then(p2).matrix != neg_one:
        raise ArithmeticError("The chosen Gram and action fail the module hypothesis")
    # Replay the integral orbit; the graph only establishes coordinate support.
    powers = [tuple(multiplier*int(i == 0) for i in range(n))]
    for _ in range(1, n):
        powers.append(tuple(sum(a*b for a, b in zip(row, powers[-1])) for row in P))
    columns = tuple(zip(*powers))
    cyc_gram = tuple(tuple(sum(u[i]*M.gram[i][j]*v[j] for i in range(n) for j in range(n))
                           for v in powers) for u in powers)
    cyc = Lattice("R x", cyc_gram)
    include = LatticeMap(cyc, M, columns)
    index, cyc_sq, sat_sq = index_identity(include)
    bound = cyc.gram[0][0]**n
    axes = coordinate_closure(act, (0,))
    if (axes != tuple(range(n)) or not include.is_isometric_embedding
            or cyc_sq > bound or any(cyc.gram[i][i] != cyc.gram[0][0] for i in range(n))):
        raise ArithmeticError("Orbit support, index or Hadamard check failed")
    return ModuleLineWitness(axes, sat_sq, cyc_sq, index, cyc.gram[0][0], bound)


def main():
    w = degree_four_line()
    print(w)
    print("nd(Rx) versus ||x||:", compare_normalized_det(w.cyclic_det_sq, 4, w.vector_norm_sq, 1))


if __name__ == "__main__":
    main()
