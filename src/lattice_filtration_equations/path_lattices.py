"""CLXIII. Optimize signed local step exponents by varying middle lattices.

All matrices use column vectors. A basis B denotes B Z_(p)^d, and None
denotes minus infinity for an exponent. Endpoint coordinates stay fixed.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, lcm

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from .chain_gauge import KernelPath, LocalInputs, _exponent, _local_inputs, _maximum, _prime
from .dual_examples import inverse
from .transformations import exact_matrix, identity_matrix, matmul
from .weighted_kernels import MeasuredSet, WeightedKernel


def _scale(scalar, matrix):
    return tuple(tuple(scalar*x for x in row) for row in matrix)


def _path_bound(p, path):
    exps = [_exponent(((path.coefficient,),), p)]
    exps.extend(_exponent(step.operator, p) for step in path.steps)
    return None if None in exps else sum(exps)


def _span(p, power, block):
    """Basis for the sum of an image and a full scalar lattice."""
    unit = identity_matrix(len(block))
    generators = (block, _scale(Fraction(p)**power, unit))
    d = lcm(*(x.denominator for m in generators for row in m for x in row))
    integral = Matrix.hstack(*(Matrix([[int(d*x) for x in row] for row in m])
                               for m in generators))
    basis = hermite_normal_form(integral)
    return tuple(tuple(Fraction(int(x), d) for x in row) for row in basis.tolist())


def rebase_path(path, bases):
    """Change internal coordinates, retaining the point masses as encoding data."""
    if type(path) is not KernelPath:
        raise ValueError("Expected a kernel path")
    bases = tuple(bases)
    if len(bases) != len(path.steps)-1:
        raise ValueError("Supply one basis per internal occurrence")
    right = identity_matrix(len(path.steps[0].source.labels))
    changed = []
    for i, step in enumerate(path.steps):
        n = len(step.target.labels)
        basis = exact_matrix(bases[i], n, n) if i < len(bases) else identity_matrix(n)
        op = matmul(inverse(basis), matmul(step.operator, right))
        # WeightedKernel multiplies by source masses when evaluated.
        entries = tuple(tuple(a/w for a, w in zip(row, step.source.weights)) for row in op)
        changed.append(WeightedKernel(step.source, step.target, entries))
        right = basis
    return KernelPath(path.coefficient, tuple(changed))


@dataclass(frozen=True)
class PathChoice:
    bases: tuple
    path: KernelPath
    infimum: int | None
    bound: int | None

    @property
    def attained(self):
        return self.infimum == self.bound


def balance_path(prime, path, *, fallback=0):
    """Choose a separate lattice per internal occurrence, even at repeated nodes.

    For a zero product with nonzero factors, meet any given integer fallback.
    """
    p = _prime(prime)
    if type(path) is not KernelPath or type(fallback) is not int:
        raise ValueError("Expected a kernel path and integer fallback")
    if _path_bound(p, path) is None:
        bases = tuple(identity_matrix(len(a.target.labels)) for a in path.steps[:-1])
        return PathChoice(bases, path, None, None)

    suffix = _scale(path.coefficient, path.steps[-1].operator)
    exps = []
    for step in reversed(path.steps[:-1]):
        exps.append(_exponent(suffix, p))
        suffix = matmul(suffix, step.operator)
    optimum = _exponent(suffix, p)
    target = fallback if optimum is None else optimum
    bases = []
    prev = identity_matrix(len(path.steps[0].source.labels))
    for step, e in zip(path.steps, reversed(exps)):
        # Extra directions must have small enough image under the remaining suffix.
        prev = _span(p, 0 if e is None else e-target, matmul(step.operator, prev))
        bases.append(prev)
    changed = rebase_path(path, bases)
    bound = _path_bound(p, changed)
    if bound is None or bound > target or (optimum is not None and bound != optimum):
        raise ArithmeticError("Incorrect free path bound")
    return PathChoice(tuple(bases), changed, optimum, bound)


def _max_mean(weights):
    """Exact maximum over closed walks of lengths 1 through n, with witness."""
    n = len(weights)
    best, witness = None, ()
    for start in range(n):
        walks = {start: (0, (start,))}
        for length in range(1, n+1):
            following = {}
            for i, (score, walk) in walks.items():
                for j, w in enumerate(weights[i]):
                    if w is None:
                        continue
                    if j not in following or following[j][0] < score+w:
                        following[j] = score+w, walk+(j,)
            walks = following
            if start in walks:
                total, walk = walks[start]
                mean = Fraction(total, length)
                if best is None or mean > best:
                    best, witness = mean, walk
    return best, witness


def _potentials(weights, target, floors=None):
    """Longest walk values from a virtual source with arcs of the given weights."""
    n = len(weights)
    edges = [(i, j, w-target) for i, row in enumerate(weights)
             for j, w in enumerate(row) if w is not None]
    a = [0]*n if floors is None else list(floors)
    for _ in range(n-1):
        previous = a.copy()
        for i, j, gain in edges:
            a[j] = max(a[j], previous[i]+gain)
        if a == previous:
            break
    if any(a[j] < a[i]+gain for i, j, gain in edges):
        raise ArithmeticError("Infeasible potential")
    return tuple(a)


@dataclass(frozen=True)
class MiddleChoice:
    """Weights, walk and shifts use compact vertex numbers into active."""
    lattice: LocalInputs
    paths: tuple
    active: tuple
    weights: tuple
    walk: tuple
    mean: Fraction | None
    shifts: tuple
    limit: int
    infimum: int | None
    bound: int | None

    @property
    def attained(self):
        return self.infimum == self.bound


def shared_middle(prime, *paths, limit=None):
    """Largest local sublattice of the standard middle lattice at a step limit.

    Default to the optimum for a finite infimum, or zero otherwise. For an
    acyclic graph with active paths, every integer limit is feasible, but
    no minimum exists. The closed walk witnesses the finite obstruction.
    """
    p = _prime(prime)
    if limit is not None and type(limit) is not int:
        raise ValueError("Expected an integer limit")
    if not paths or any(type(x) is not KernelPath or len(x.steps) != 2 for x in paths):
        raise ValueError("Expected two-step paths")
    first, last = paths[0].steps
    if any(x.steps[0].source != first.source or x.steps[0].target != first.target
           or x.steps[1].target != last.target for x in paths):
        raise ValueError("Paths must share their three measured sets")

    active = tuple(i for i, x in enumerate(paths) if _path_bound(p, x) is not None)
    dim = len(first.target.labels)
    if not active:
        return MiddleChoice(_local_inputs((), dim, p), paths, (), (), (), None,
                            (), 0 if limit is None else limit, None, None)

    entries = [paths[i].steps[0].operator for i in active]
    exits = [_scale(paths[i].coefficient, paths[i].steps[1].operator) for i in active]
    weights = tuple(tuple(_exponent(matmul(g, f), p) for f in entries) for g in exits)
    mean, walk = _max_mean(weights)
    if mean is not None:
        # The closed walk certifies the raw rational mean from below.
        # Feasible potentials before rounding independently certify it from above.
        if (len(walk) < 2 or walk[0] != walk[-1] or
                sum(weights[i][j] for i, j in zip(walk, walk[1:])) != mean*(len(walk)-1)):
            raise ArithmeticError("Invalid closed walk")
        _potentials(weights, mean)
    optimum = None if mean is None else ceil(mean)
    if limit is None:
        limit = 0 if optimum is None else optimum
    if optimum is not None and limit < optimum:
        raise ValueError(f"Limit below the minimum shared step bound {optimum}")

    # The least shifts give the weakest necessary exit congruences.
    # Their intersection already contains every required scaled image.
    shifts = _potentials(weights, limit, [_exponent(f, p) for f in entries])
    guards = [_scale(Fraction(p)**(limit-a), g) for g, a in zip(exits, shifts)]
    lattice = _local_inputs(guards, dim, p)
    changed = tuple(rebase_path(path, (lattice.columns,)) for path in paths)
    for i, a in zip(active, shifts):
        entry, exit_step = changed[i].steps
        exit_op = _scale(changed[i].coefficient, exit_step.operator)
        if _exponent(entry.operator, p) != a or _exponent(exit_op, p) > limit-a:
            raise ArithmeticError("Basis fails an entry or exit constraint")
    bound = _maximum(_path_bound(p, x) for x in changed)
    if bound is None or bound > limit or (optimum is not None and bound < optimum):
        raise ArithmeticError("Incorrect shared bound")
    return MiddleChoice(lattice, changed, active, weights, walk, mean, shifts, limit, optimum, bound)


def example(prime=3, depth=3):
    """Two equal composites taken with opposite signs."""
    if type(depth) is not int or depth < 1:
        raise ValueError("Expected positive depth")
    n = _prime(prime)**depth
    x = MeasuredSet("line", ("x",), (1,))
    y = MeasuredSet("plane", ("u", "v"), (1, 1))
    first = KernelPath(1, (WeightedKernel(x, y, ((1,), (0,))),
                           WeightedKernel(y, x, ((1, Fraction(1, n)),))))
    second = KernelPath(-1, (WeightedKernel(x, y, ((0,), (1,))),
                             WeightedKernel(y, x, ((1, 1),))))
    return first, second


def main():
    paths = example()
    result = shared_middle(3, *paths)
    print("Independent bounds", tuple(balance_path(3, x).bound for x in paths))
    print("Cross exponents", result.weights)
    print("Closed walk and mean", result.walk, result.mean)
    print("Shared optimum", result.bound)
    print("Largest optimal sublattice", result.lattice.columns)


if __name__ == "__main__":
    main()
