"""LI draft: the same Euclidean lattice under two power-of-two actions."""

from dataclasses import dataclass

from .slope_module_bridge import coordinate_closure
from .transformations import Lattice, LatticeMap, change_basis, prefix_quotient


@dataclass(frozen=True)
class ModuleDefinitionWitness:
    z_rank: int
    degrees: tuple
    module_ranks: tuple
    original_orbit: tuple
    squared_orbit: tuple
    quotient_gram: tuple
    quotient_action: tuple
    dual_action: tuple
    control: tuple


def _shift(signed=True):
    return tuple(tuple(int(i == j+1) + (1-2*int(signed))*int(i == 0 and j == 3)
                       for j in range(4)) for i in range(4))


def _support(a):
    return tuple(tuple(bool(x) for x in row) for row in a)


def restriction_witness():
    """Square an order-eight isometry and descend through a new saturated submodule."""
    P = _shift()
    J = ((0, -1), (1, 0))
    eye = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    minus_eye = tuple(tuple(-x for x in row) for row in eye)
    lattice = Lattice("X", tuple(tuple(3*int(i == j) + P[i][j] + P[j][i]
                                      for j in range(4)) for i in range(4)))
    action = LatticeMap(lattice, lattice, P)
    squared = action.then(action)
    fourth = squared.then(squared)
    if not action.is_isometric_isomorphism or fourth.matrix != minus_eye:
        raise ArithmeticError("The chosen action is not a degree-four structure")
    original, restricted = (coordinate_closure(a, (0,)) for a in (action, squared))
    order = restricted + tuple(i for i in range(4) if i not in restricted)
    b = change_basis(lattice, tuple(tuple(int(i == j) for j in order)
                                    for i in range(4)), "X adapted")
    quotient = prefix_quotient(b.source, len(restricted), "X/W").map
    descended = LatticeMap(quotient.target, quotient.target, J)
    adapted = b.then(squared).then(b.inverse())
    if not descended.is_isometric_isomorphism or adapted.then(quotient) != quotient.then(descended):
        raise ArithmeticError("The squared action did not descend isometrically")
    dual_action = squared.inverse().dual()
    if not dual_action.is_isometric_isomorphism or dual_action.then(dual_action).matrix != minus_eye:
        raise ArithmeticError("The contragredient action fails the degree-two check")
    standard = Lattice("standard", eye)
    unsigned = LatticeMap(standard, standard, _shift(signed=False))
    us2 = unsigned.then(unsigned)
    control = (_support(P) == _support(unsigned.matrix),
               unsigned.is_isometric_isomorphism, us2.then(us2).matrix == minus_eye)
    return ModuleDefinitionWitness(lattice.rank, (4, 2), (1, 2), original, restricted,
                                   quotient.target.gram, descended.matrix,
                                   dual_action.matrix, control)


if __name__ == "__main__":
    print(restriction_witness())
