"""CLX. Integral sources of finite Gauss paths in one cyclotomic basis.

One route uses local exponents only. The bounded second route builds the
actual integral inclusion from rational maps and checks the Smith factors.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm, prod

from sympy import Matrix, ZZ, cyclotomic_poly, divisors, eye, mobius, totient
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

from .filtration import Stage
from .matrix_gauss import GaussScale, PrimePlace
from .transformations import Lattice, LatticeMap
from .weighted_kernels import WeightedKernel


@dataclass(frozen=True)
class GaussStep:
    """Divide by a raw Gauss multiplier by default, or multiply if inverse=False."""
    scale: GaussScale
    inverse: bool = True

    def __post_init__(self):
        if type(self.scale) is not GaussScale or type(self.inverse) is not bool:
            raise ValueError("Expected a Gauss scale and a Boolean inverse selector")

    def operator(self):
        return self.scale.operator(inverse=self.inverse)


@dataclass(frozen=True)
class LocalDemand:
    """Pairs (u, exponent) for the embeddings of a common character root."""
    prime: int
    character_order: int
    thresholds: tuple


@dataclass(frozen=True)
class DomainProfile:
    """Smith factors of the inclusion of the simultaneous integral source."""
    order: int
    local: tuple | None  # None when computed by the rational difference route.
    smith: tuple

    @property
    def index(self):
        return prod(self.smith)

    @property
    def denominator(self):
        """Least positive m with m times the entire input lattice admissible."""
        return self.smith[-1]


@dataclass(frozen=True)
class GaussLattice:
    """Inclusion in power coordinates. Stages are in the inclusion's source basis."""
    profile: DomainProfile
    inclusion: LatticeMap
    filtration: tuple


def _validated(paths, prefixes):
    if type(prefixes) is not bool:
        raise ValueError("Expected a Boolean prefix selector")
    paths = tuple(tuple(path) for path in paths)
    steps = tuple(step for path in paths for step in path)
    if not steps or any(type(step) is not GaussStep for step in steps):
        raise ValueError("Provide at least one typed Gauss step across the paths")
    order = steps[0].scale.order
    if any(step.scale.order != order for step in steps):
        raise ValueError("All steps must use the same cyclotomic order")
    if any(order > step.scale.max_order for step in steps):
        raise ValueError("Cyclotomic order exceeds the materialization budget")
    return paths, order


def _weight(place, u):
    """Digit sum of the negative exponent in the chosen residue embedding."""
    p = place.prime
    r = (-u*place.power) % (p**place.degree - 1)
    total = 0
    while r:
        r, digit = divmod(r, p)
        total += digit
    return total


def _debt(step, p, u):
    """Signed valuation in units of zeta_p - 1 in the smaller local ring."""
    scale = step.scale
    base = (p-1) * (scale.n*scale.t + scale.t*(scale.t-1)//2)
    valuation = sum(v.degree*base + scale.t*_weight(v, u)
                    for v in scale.places if v.prime == p)
    return valuation if step.inverse else -valuation


def _threshold(paths, p, u, prefixes):
    bound = 0
    for path in paths:
        total = 0
        for step in path:
            total += _debt(step, p, u)
            if prefixes:
                bound = max(bound, total)
        bound = max(bound, total)
    return bound


def _profile(paths, order, prefixes):
    orders = {}
    for path in paths:
        for step in path:
            for v in step.scale.places:
                orders[v.prime] = lcm(orders.get(v.prime, 1), v.order)
    h = int(totient(order))
    smith = [1]*h
    local = []
    for p, d in sorted(orders.items()):
        # Use the SAME u throughout a component. Sorting individual steps
        # first would discard the relative positions of their prime ideals.
        # For F_9 retain all Frobenius conjugates. A component of residue
        # degree f contributes each of its elementary exponents f times.
        thresholds = tuple((u, _threshold(paths, p, u, prefixes))
                           for u in range(1, d) if gcd(u, d) == 1)
        local.append(LocalDemand(p, d, thresholds))
        copies, remainder = divmod(h, (p-1)*len(thresholds))
        if remainder or copies < 1:
            raise ArithmeticError("Inconsistent cyclotomic extension degree")
        elementary = []
        for _, k in thresholds:
            b, r = divmod(k, p-1)
            elementary.extend([b]*(p-1-r) + [b+1]*r)
        for i, exponent in enumerate(sorted(elementary*copies)):
            smith[i] *= p**exponent
    return DomainProfile(order, tuple(local), tuple(smith))


def normalization_domain(*paths, prefixes=True):
    """Profile of the largest simultaneous integral input lattice.

    Each path is an iterable of GaussStep in application order. The default
    requires integrality after every step. Set prefixes=False to check only
    each endpoint. At least one step is needed to specify the ambient order.
    """
    paths, order = _validated(paths, prefixes)
    return _profile(paths, order, prefixes)


def trace_gram(order, *, max_rank=16):
    """Tr(conj(x)*y) on the power basis, evaluated by Ramanujan sums."""
    if type(order) is not int or order < 1:
        raise ValueError("Expected a positive cyclotomic order")
    if type(max_rank) is not int or max_rank < 1:
        raise ValueError("Expected a positive rank budget")
    h = int(totient(order))
    if h > max_rank:
        raise ValueError("Trace Gram exceeds rank budget")
    row = [sum(d*int(mobius(order//d)) for d in divisors(gcd(order, j)))
           for j in range(h)]
    return tuple(tuple(row[abs(i-j)] for j in range(h)) for i in range(h))


def _guards(paths, prefixes):
    for path in paths:
        cumulative = None
        for step in path:
            kernel = step.operator()
            cumulative = kernel if cumulative is None else cumulative.then(kernel)
            if prefixes:
                yield cumulative.cleared()
        if not prefixes and cumulative is not None:
            yield cumulative.cleared()


def _integer_rows(matrix):
    if not all(x.is_Integer for x in matrix):
        raise ArithmeticError("Nonintegral basis or Gram matrix")
    return tuple(tuple(map(int, row)) for row in matrix.tolist())


def certified_domain(*paths, prefixes=True, max_rank=16):
    """Build the column HNF from rational guards. Check Smith and inclusion.

    The filtration uses cyclotomic symmetry for these trace ideals only.
    No generic bounded congruence or canonical filtration API is changed.
    """
    paths, order = _validated(paths, prefixes)
    gram = trace_gram(order, max_rank=max_rank)
    profile = _profile(paths, order, prefixes)
    guards = tuple(_guards(paths, prefixes))
    return _certify(profile, guards, gram)


def _certify(profile, guards, gram):
    order, h = profile.order, len(gram)
    common = lcm(*(c.denominator for c in guards))
    if common != profile.denominator:
        raise ArithmeticError("Local prediction disagrees with rational denominators")

    # The dual of the desired domain is generated by the coordinate forms
    # and all guard rows. Clear their denominators before taking column HNF.
    cols = [common*eye(h)]
    for c in guards:
        if c.denominator > 1:
            cols.append((common//c.denominator)*Matrix(c.numerator).T)
    dual = hermite_normal_form(Matrix.hstack(*cols))
    basis = hermite_normal_form(Matrix(_integer_rows(common*dual.inv().T)))
    smith = smith_normal_form(basis, domain=ZZ)
    if tuple(abs(int(smith[i, i])) for i in range(h)) != profile.smith:
        raise ArithmeticError("Independent Smith computation disagrees")
    for c in guards:
        if any(a % c.denominator for a in Matrix(c.numerator)*basis):
            raise ArithmeticError("A basis column violates a divisibility condition")

    # Exhibit the symmetry whose irreducible rational action excludes any
    # nontrivial canonical stage. The last column uses the cyclotomic relation.
    phi = cyclotomic_poly(order, polys=True)
    shift = Matrix(h, h, lambda i, j: -phi.nth(i) if j == h-1 else int(i == j+1))
    _integer_rows(basis.inv()*shift*basis)
    if shift.T*Matrix(gram)*shift != Matrix(gram):
        raise ArithmeticError("Root action does not preserve the trace metric")
    target = Lattice(f"Cyclotomic order {order} with trace metric", gram)
    source = Lattice("Integral Gauss inputs", _integer_rows(basis.T*Matrix(gram)*basis))
    inclusion = LatticeMap(source, target, _integer_rows(basis))
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("Incorrect induced metric")
    det = int(source.det_squared)
    stages = (Stage((), 1, None, 0), Stage(_integer_rows(eye(h)), det, Fraction(det), h))
    return GaussLattice(profile, inclusion, stages)


def _endpoint(path, identity):
    result = identity
    for step in path:
        result = result.then(step.operator())
    return result


def agreement_domain(left, right, *, modulus=1, max_rank=16):
    """Inputs with (left - right)(x) in modulus times the coefficient ring.

    This compares endpoints in K / (modulus O). Neither individual endpoint
    has to be integral. An empty path denotes the identity.
    """
    if type(modulus) is not int or modulus < 1:
        raise ValueError("Expected a positive integer modulus")
    paths, order = _validated((left, right), False)
    gram = trace_gram(order, max_rank=max_rank)
    h = len(gram)
    first = next(step for path in paths for step in path)
    identity = WeightedKernel.identity(first.operator().source)
    a, b = (_endpoint(path, identity) for path in paths)
    diff = tuple(tuple((x-y)/modulus for x, y in zip(row, other))
                 for row, other in zip(a.operator, b.operator))
    guard = WeightedKernel(a.source, a.target, diff).cleared()
    diagonal = smith_normal_form(Matrix(guard.numerator), domain=ZZ)
    d = guard.denominator
    smith = tuple(d//gcd(d, int(diagonal[i, i])) for i in reversed(range(h)))
    return _certify(DomainProfile(order, None, smith), (guard,), gram)


def main():
    a, b = (GaussStep(GaussScale((PrimePlace(5, k),), 1)) for k in (1, 3))
    for label, paths in (("repeat", ((a, a),)), ("pair", ((a, b),)),
                         ("both", ((a, a), (a, b)))):
        result = certified_domain(*paths)
        print(label, result.profile.smith, "index", result.profile.index,
              "denominator", result.profile.denominator,
              "stage ranks", tuple(s.rank for s in result.filtration))
    def twist(frequency):
        places = (PrimePlace(3, 1), PrimePlace(7, 2, frequency))
        return (GaussStep(GaussScale(places, 1)),)
    left, right = twist(1), twist(3)
    print("Both integral", normalization_domain(left, right).index,
          "difference integral", agreement_domain(left, right).profile.index)


if __name__ == "__main__":
    main()
