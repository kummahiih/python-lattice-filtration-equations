"""CLXVIII. Rational heights and a completed Gram determinant bound.

Use the standard source metric. The identity with multiplier one is
always allowed. Extra injective maps may have larger target lattices.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from math import prod

from .advanced_examples import matmul, transpose
from .chain_gauge import LocalInputs, _local_inputs, _ord
from .chain_minors import _same_types
from .denominator_clearing import _prime
from .dual_examples import determinant
from .rational_product_formula import product_formula
from .rational_twists import _p_integral
from .transformations import Lattice, exact_matrix, identity_matrix


def _nonzero(x):
    if type(x) not in (int, F) or not x:
        raise ValueError("Expected a nonzero integer or Fraction")
    return native_fraction(x)


def _valuation(x, p):
    return _ord(x.numerator, p) - _ord(x.denominator, p)


@dataclass(frozen=True)
class SignedHeight:
    """The unique positive rational with the prescribed finite orders."""
    orders: tuple[tuple[int, int], ...]

    @property
    def representative(self):
        return prod((F(p)**v for p, v in self.orders), start=F(1))

    @property
    def minimum(self):
        """Least multiplicative budget, also a minimizing multiplier."""
        return 1 / self.representative

    def cost(self, multiplier):
        """Best budget at a fixed nonzero rational multiplier."""
        h = abs(_nonzero(multiplier))
        return h * (h * self.representative).denominator

    def verifies(self, tail, overrides=()):
        try:
            expected = signed_height(tail, overrides)
            return _same_types(self, expected) and self == expected
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def signed_height(tail, overrides=()):
    """Finite changes (prime, value) to a constant nonzero rational family."""
    orders = dict(product_formula(tail).valuations)
    seen = set()
    for prime, datum in overrides:
        p = _prime(prime)
        if p in seen:
            raise ValueError("Duplicate prime in height family")
        seen.add(p)
        orders[p] = _valuation(_nonzero(datum), p)
    return SignedHeight(tuple(sorted((p, v) for p, v in orders.items() if v)))


def _gram_det(columns, metric):
    return determinant(matmul(transpose(columns), matmul(metric, columns)))


@dataclass(frozen=True)
class AuxiliaryLift:
    """A rational full-column-rank map with target metric and auxiliary scalar."""
    target: Lattice
    matrix: tuple
    gamma: F

    def __post_init__(self):
        if type(self.target) is not Lattice:
            raise ValueError("Expected a target lattice")
        rows = tuple(tuple(row) for row in self.matrix)
        if not rows or not rows[0]:
            raise ValueError("Expected a positive source dimension")
        matrix = exact_matrix(rows, self.target.rank, len(rows[0]))
        object.__setattr__(self, "matrix", matrix)
        object.__setattr__(self, "gamma", _nonzero(self.gamma))
        if self.volume_squared <= 0:
            raise ValueError("Lift must be injective")

    @property
    def volume_squared(self):
        return _gram_det(self.matrix, self.target.gram)


@dataclass(frozen=True)
class LocalCompletion:
    prime: int
    allowed: tuple[str, ...]
    selected: str
    correction: LocalInputs
    inverse_square: F
    volume_ratio: F
    corrected_gram: F
    # (name, scalar exponent, volume exponent) for every allowed lift.
    options: tuple[tuple[str, int, int], ...]

    @property
    def exponent(self):
        return _valuation(self.corrected_gram, self.prime)


@dataclass(frozen=True)
class CompletionBound:
    original_gram: F
    max_auxiliary_norm_sq: F
    auxiliary_count: int
    basis_gram: F
    places: tuple[LocalCompletion, ...]
    scalar: SignedHeight
    volume: SignedHeight

    @property
    def index(self):
        return prod(place.correction.index for place in self.places)

    @property
    def real_loss(self):
        return self.original_gram * self.max_auxiliary_norm_sq**self.auxiliary_count / self.basis_gram

    @property
    def finite_loss(self):
        return prod(place.prime**place.exponent for place in self.places)

    @property
    def bound(self):
        """The exponential of the sum in the lower-bound inequality."""
        return (self.original_gram * self.index**2 * self.volume.minimum
                * (self.max_auxiliary_norm_sq * self.scalar.minimum)**self.auxiliary_count)

    @property
    def best_schedule(self):
        """One optimal selection for these fixed allowed sets, ties by name."""
        m = self.auxiliary_count
        return tuple((place.prime, place.allowed,
                      min((m*a + r, name) for name, a, r in place.options)[1])
                     for place in self.places)

    @property
    def coupling_factor(self):
        """Optimum divided by the possibly unattainable separate minima."""
        m = self.auxiliary_count
        result = 1
        for place in self.places:
            pairs = [(m*a, r) for _, a, r in place.options]
            gap = min(x+y for x, y in pairs) - min(x for x, _ in pairs) - min(y for _, y in pairs)
            result *= place.prime**gap
        return result

    def verifies(self, basis, original_count, lifts=(), schedule=()):
        """Replay against the proposed basis, all allowed maps and chosen twists."""
        try:
            expected = complete_basis(basis, original_count, lifts, schedule)
            return _same_types(self, expected) and self == expected
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def _local_completion(p, allowed, selected, maps, basis, n, gram):
    """Clear the first n columns jointly. The rest get the map's own gamma."""
    guards = {}
    auxiliaries = {}
    for name in allowed:
        lift = maps[name]
        if not _p_integral(lift.target.gram, p):
            raise ValueError("Every allowed metric must be p-integral")
        image = matmul(lift.matrix, basis)
        guards[name] = tuple(row[:n] for row in image)
        aux = tuple(tuple(lift.gamma * x for x in row[n:]) for row in image)
        if not _p_integral(aux, p):
            raise ValueError("Scaled auxiliary images must be integral for every allowed lift")
        auxiliaries[name] = aux

    u = _local_inputs(guards.values(), n, p)
    first = matmul(guards[selected], u.columns)
    corrected = tuple(a + b for a, b in zip(first, auxiliaries[selected]))
    lift = maps[selected]
    value = _gram_det(corrected, lift.target.gram)
    factor = lift.gamma**(-2)
    ratio = 1 / lift.volume_squared
    if (value <= 0 or value.denominator % p == 0
            or value * ratio * factor**(len(basis)-n) != gram * u.index**2):
        raise ArithmeticError("Corrected Gram determinant identity failed")
    options = tuple((name, 2*_valuation(maps[name].gamma, p),
                     _valuation(maps[name].volume_squared, p)) for name in allowed)
    return LocalCompletion(p, allowed, selected, u, factor, ratio, value, options)


def _schedule(schedule, maps):
    choices = {}
    for prime, names, selected in schedule:
        p = _prime(prime)
        if p in choices:
            raise ValueError("Duplicate prime in schedule")
        if isinstance(names, str):
            raise ValueError("Use a collection of allowed names")
        allowed = tuple(names)
        if (any(type(name) is not str or name not in maps for name in allowed)
                or len(set(allowed)) != len(allowed) or "I" not in allowed
                or type(selected) is not str or selected not in allowed):
            raise ValueError("Use distinct known names including I and the selected lift")
        choices[p] = tuple(sorted(allowed)), selected
    return choices


def complete_basis(basis, original_count, lifts=(), schedule=()):
    """Columns [Y | Z] in a standard source, with n original columns Y.

    Lifts are named by their targets. A schedule entry is (prime, allowed
    names, selected name). Outside the schedule only I acts, with gamma=1.
    The input Z must already be integral under I. All denominator primes
    of Y and all prime divisors of the squared determinant are automatic.
    """
    basis = tuple(tuple(row) for row in basis)
    d, n = len(basis), original_count
    if type(n) is not int or not 1 <= n <= d:
        raise ValueError("Expected one to d original columns")
    basis = exact_matrix(basis, d, d)
    gram = determinant(basis)**2
    if not gram:
        raise ValueError("Completion must be a basis")
    identity = identity_matrix(d)
    maps = {"I": AuxiliaryLift(Lattice("I", identity), identity, 1)}
    for lift in lifts:
        if type(lift) is not AuxiliaryLift or len(lift.matrix[0]) != d:
            raise ValueError("Each lift must have the given source dimension")
        name = lift.target.name
        if name in maps:
            raise ValueError("Duplicate lift name or reserved identity I")
        maps[name] = lift
    choices = _schedule(schedule, maps)

    y = tuple(row[:n] for row in basis)
    z = transpose(basis)[n:]
    if any(x.denominator != 1 for col in z for x in col):
        raise ValueError("The identity requires integral auxiliary columns")
    longest = max((sum(x*x for x in col) for col in z), default=F(1))
    primes = set(choices)
    primes.update(p for p, _ in product_formula(gram).valuations)
    for denominator in {x.denominator for row in y for x in row}:
        primes.update(p for p, _ in product_formula(denominator).valuations)
    places = tuple(_local_completion(p, *choices.get(p, (("I",), "I")),
                                     maps, basis, n, gram) for p in sorted(primes))
    scalar = signed_height(1, ((a.prime, a.inverse_square) for a in places))
    volume = signed_height(1, ((a.prime, a.volume_ratio) for a in places))
    result = CompletionBound(_gram_det(y, identity), longest, d-n, gram, places,
                             scalar, volume)
    if result.real_loss < 1 or result.bound != result.real_loss * result.finite_loss:
        raise ArithmeticError("Completion loss factorization failed")
    return result


def ternary_completion(trace_metric=False):
    """Use the evaluated pair of inverse Gauss operators at 3."""
    from .simultaneous_flags import ternary_gauss
    data = ternary_gauss()
    first, second = data.paths[0].steps
    matrix = first.then(second).operator
    metric = data.base.target.gram if trace_metric else identity_matrix(2)
    lift = AuxiliaryLift(Lattice("T", metric), matrix, 3)
    return complete_basis(identity_matrix(2), 1, (lift,), ((3, ("I", "T"), "T"),))


def main():
    family = signed_height(1, ((2, 4), (3, F(1, 3))))
    print("Fixed multiplier one and optimum", family.cost(1), family.minimum)
    for trace in (False, True):
        result = ternary_completion(trace)
        print("Trace metric" if trace else "Standard metric",
              result.index, result.scalar.minimum, result.volume.minimum,
              result.finite_loss, result.real_loss, result.bound)


if __name__ == "__main__":
    main()
