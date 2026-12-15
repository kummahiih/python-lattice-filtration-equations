"""CLXV. Simultaneous local bounds and one canonical line in a fixed plane."""

from dataclasses import dataclass
from math import prod

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from .arithmetic_flag_control import _plane, _primitive, divisors, minimum_index
from .chain_gauge import KernelPath, _maximum, _ord, _prime
from .dual_examples import determinant, inverse
from .one_prime_flags import _generator_in_basis, _line_inclusion, _precision, _pullback
from .path_lattices import _path_bound, rebase_path, shared_middle
from .saturated_agreement import _bezout
from .transformations import Lattice, LatticeMap, matmul, transpose
from .weighted_kernels import MeasuredSet, WeightedKernel


def _intersection(locals_):
    """Integer intersection of full plane lattices of pairwise coprime indices."""
    index = prod(entry.index for entry in locals_)
    blocks = [Matrix(entry.columns)*(index//entry.index) for entry in locals_]
    hnf = hermite_normal_form(Matrix.hstack(*blocks))
    basis = tuple(tuple(map(int, row)) for row in hnf.tolist())
    if abs(determinant(basis)) != index:
        raise ArithmeticError("Incorrect joint index")
    for entry in locals_:
        change = matmul(inverse(entry.columns), basis)
        if any(x.denominator != 1 for row in change for x in row):
            raise ArithmeticError("Joint basis violates a local constraint")
    return basis


def _bound(prime, paths, basis):
    return _maximum(_path_bound(prime, rebase_path(x, (basis,))) for x in paths)


@dataclass(frozen=True)
class SimultaneousLine:
    """All relative coordinates and indices refer to base.source."""
    paths: tuple
    limits: tuple
    base: LatticeMap
    direction: tuple
    generator: tuple
    precisions: tuple
    geometric_minimum: int
    relative_index: int
    inclusion: LatticeMap
    bounds: tuple

    @property
    def base_index(self):
        return int(abs(determinant(self.base.matrix)))

    @property
    def index(self):
        return self.base_index*self.relative_index

    def count_relative(self, m, *, max_checks=100000):
        """Count all compatible realizations of relative index m, including shears.

        The cap is on local residue tests. The existing divisor routine also
        bounds its input. Failure to finish is reported, never a partial count.
        """
        if type(max_checks) is not int or max_checks < 1:
            raise ValueError("Expected a positive residue budget")
        x, y = self.generator
        _, a, b = _bezout(x, y)
        adapted = matmul(self.base.matrix, ((x, -b), (y, a)))
        plane = self.base.source
        v = (self.generator,)
        length2 = matmul(v, matmul(plane.gram, transpose(v)))[0][0]
        total = checks = 0
        for k in divisors(m):
            if k**4 * length2**2 >= m*m * plane.det_squared:
                continue
            count = k
            for p, limit in self.limits:
                if m % p:
                    continue  # Any basis of this index is locally unimodular.
                modulus = p**_ord(k, p)
                checks += modulus
                if checks > max_checks:
                    raise ValueError("Local residue budget exceeded")
                passed = 0
                for r in range(modulus):
                    basis = matmul(adapted, ((k, r), (0, m//k)))
                    actual = _bound(p, self.paths, basis)
                    passed += actual is None or actual <= limit
                count = count//modulus * passed
                if not count:
                    break
            total += count
        return total


def simultaneous_line(ambient, direction, *paths, limits):
    """Find the unique minimizer for one family at distinct selected primes.

    limits is a nonempty iterable of (prime, integer limit or None) pairs.
    None uses the default local choice from shared_middle. The total index
    may have prime factors outside the selected set.
    """
    _plane(ambient)
    direction = _primitive(direction)
    requests = {}
    for p, limit in limits:
        _prime(p)
        if p in requests:
            raise ValueError("Repeated prime")
        requests[p] = limit
    if not requests:
        raise ValueError("Specify at least one prime")
    choices = [(p, shared_middle(p, *paths, limit=requests[p])) for p in sorted(requests)]
    if len(choices[0][1].lattice.columns) != 2:
        raise ValueError("Expected a plane at the shared node")
    basis = _intersection(tuple(c.lattice for p, c in choices))
    plane = Lattice("joint compatible middle", _pullback(ambient, basis))
    base = LatticeMap(plane, ambient, basis)
    v = _generator_in_basis(basis, direction)
    n = minimum_index(plane, v)

    # A primitive generator in the joint lattice differs from each local
    # primitive generator by a unit there. Determinant valuations agree.
    precisions = tuple((p, _precision(p, c, _generator_in_basis(c.lattice.columns, direction)))
                       for p, c in choices)
    m = n
    while any(q is not None and _ord(m, p) > q for p, q in precisions):
        m += 1
    inclusion = _line_inclusion(ambient, basis, plane, v, m)
    bounds = []
    for p, c in choices:
        bound = _bound(p, paths, inclusion.matrix)
        if bound is not None and bound > c.limit:
            raise ArithmeticError("Chosen lattice exceeds a local step limit")
        bounds.append((p, bound))
    return SimultaneousLine(paths, tuple((p, c.limit) for p, c in choices),
                            base, direction, v, precisions, n, m, inclusion, tuple(bounds))


def example(primes=(2, 3)):
    """An identity composite, with a transverse unit at every selected prime."""
    line = MeasuredSet("line", ("x",), (1,))
    middle = MeasuredSet("plane", ("u", "v"), (1, 1))
    path = KernelPath(1, (WeightedKernel(line, middle, ((0,), (1,))),
                          WeightedKernel(middle, line, ((1, 1),))))
    square = Lattice("square", ((1, 0), (0, 1)))
    return simultaneous_line(square, (1, 0), path, limits=((p, 0) for p in primes))


def ternary_gauss(primes=(2, 3)):
    """Two inverse scalar Gauss factors with the cyclotomic trace metric."""
    from .gauss_domains import trace_gram
    from .matrix_gauss import GaussScale, PrimePlace
    scale = GaussScale((PrimePlace(3, 1),), 1)
    step = scale.operator(inverse=True)
    family = KernelPath(1, (step, step))
    ambient = Lattice("ternary trace", trace_gram(scale.order))
    return simultaneous_line(ambient, (1, 5), family, limits=((p, None) for p in primes))


def main():
    result = example()
    print("Local precisions", result.precisions)
    print("Geometric and simultaneous indices", result.geometric_minimum, result.index)
    print("Counts at relative indices 1 through 20",
          [result.count_relative(m) for m in range(1, 21)])
    gauss = ternary_gauss()
    print("Gauss middle, geometric relative, final total indices",
          gauss.base_index, gauss.geometric_minimum, gauss.index)


if __name__ == "__main__":
    main()
