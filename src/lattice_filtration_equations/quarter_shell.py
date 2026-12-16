"""CLXXVII. Signed Fourier measurements on the first shell of Z^n.

Weight order is +e_1,...,+e_n,-e_1,...,-e_n. A sample is a row of
quarter turns modulo four. Public readings are (real, imaginary) pairs.
Matrices stack all real coordinates above all imaginary coordinates.
"""
from dataclasses import dataclass
from math import prod

from category_equations import from_operator
from sympy import Matrix, ZZ, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from .reference_phase import amplitude
from .transformations import Lattice, LatticeMap, identity_matrix


def _vector(values, n):
    v = tuple(values)
    if len(v) != n or any(type(x) is not int for x in v):
        raise ValueError(f"Expected {n} integers")
    return v


def _schedule(phases):
    rows = tuple(tuple(row) for row in phases)
    if not rows or not rows[0]:
        raise ValueError("Expected at least one sample and one axis")
    return tuple(tuple(s % 4 for s in _vector(row, len(rows[0]))) for row in rows)


def _rows(matrix):
    return tuple(tuple(map(int, row)) for row in matrix.tolist())


def sample(phases, weights):
    """Direct signed amplitudes in the given order, including repeated rows."""
    rows = _schedule(phases)
    n = len(rows[0])
    w = _vector(weights, 2*n)
    readings = []
    for row in rows:
        terms = [amplitude(w[i], w[n+i], turn) for i, turn in enumerate(row)]
        readings.append(tuple(map(sum, zip(*terms))))
    return tuple(readings)


def channels(phases):
    """Return the two integer matrices acting on pair sums and differences."""
    rows = _schedule(phases)
    return tuple(Matrix([[lookup[t] for t in row] for row in rows])
                 for lookup in ((1, 0, -1, 0), (0, 1, 0, -1)))


def _matrix(a, b):
    return a.row_join(a).col_join(b.row_join(-b))


def wiring():
    """Two abstract wirings. Their edges carry no implicit phase or arithmetic."""
    _, _, C = from_operator(lambda x, y: (x, y))
    inputs = C("positive") + C("negative")
    outputs = C("real") + C("imaginary")
    return inputs * C("direct") * outputs, inputs * C("pair") * C("sample") * outputs


def typed_paths(phases):
    """Direct and factored amplitude maps, both in standard coordinates."""
    a, b = channels(phases)
    m, n = a.shape
    source = Lattice("weights", identity_matrix(2*n))
    middle = Lattice("sums and differences", identity_matrix(2*n))
    target = Lattice("amplitudes", identity_matrix(2*m))
    direct = LatticeMap(source, target, _rows(_matrix(a, b)))
    pair = LatticeMap(source, middle, _rows(_matrix(eye(n), eye(n))))
    select = LatticeMap(middle, target, _rows(diag(a, b)))
    return direct, pair.then(select)


def _row_index(block):
    """Index of the generated rows in Z^n. None denotes deficient span."""
    basis = hermite_normal_form(block.T)
    if basis.cols != block.cols:
        return None
    return abs(int(basis.det()))


def excess(phases):
    """Index in the saturation divided by the unavoidable parity factor.

    Only defined for injective measurements. Return None otherwise.
    """
    a, b = channels(phases)
    i, j = _row_index(a), _row_index(b)
    return None if i is None or j is None else i*j


def _square(rows, n):
    if (type(rows) is not tuple or len(rows) != n or
            any(type(row) is not tuple or len(row) != n or
                any(type(x) is not int for x in row) for row in rows)):
        raise ValueError("Invalid integral change of basis")
    return Matrix(rows)


@dataclass(frozen=True)
class ShellChart:
    """A verifiable Smith decomposition U M V = D, with all nonzero factors."""
    phases: tuple
    left: tuple
    right: tuple
    factors: tuple

    @property
    def kernel(self):
        """A saturated basis as a tuple of weight vectors."""
        return tuple(zip(*self.right))[len(self.factors):]

    @property
    def index(self):
        """Index of the image in its saturation, also for singular schedules."""
        return prod(self.factors)

    def verify(self):
        """Check integral basis changes and the diagonal identity directly."""
        try:
            if (type(self.phases) is not tuple or
                    any(type(row) is not tuple for row in self.phases) or
                    self.phases != _schedule(self.phases)):
                return False
            a, b = channels(self.phases)
            m, n = a.shape
            f = self.factors
            if (type(f) is not tuple or len(f) > 2*min(m, n)
                    or any(type(x) is not int or x <= 0 for x in f)
                    or any(y % x for x, y in zip(f, f[1:]))):
                return False
            u, v = _square(self.left, 2*m), _square(self.right, 2*n)
            d = zeros(2*m, 2*n)
            for i, value in enumerate(f):
                d[i, i] = value
            return (abs(u.det(method="domain-ge")) == abs(v.det(method="domain-ge")) == 1
                    and u*_matrix(a, b)*v == d)
        except (ValueError, TypeError, ArithmeticError, IndexError):
            return False

    def solve(self, readings):
        """One integral preimage. All others differ by the kernel."""
        if not self.verify():
            raise ValueError("Invalid Smith chart")
        pairs = tuple(_vector(pair, 2) for pair in readings)
        if len(pairs) != len(self.phases):
            raise ValueError("Expected one pair per sample")
        z = Matrix(self.left) * Matrix([x for column in zip(*pairs) for x in column])
        if any(z[len(self.factors):]):
            raise ValueError("Record outside the rational image")
        solution = zeros(len(self.right), 1)
        for i, factor in enumerate(self.factors):
            q, r = divmod(int(z[i]), factor)
            if r:
                raise ValueError("Record fails an integral divisibility condition")
            solution[i] = q
        w = tuple(map(int, Matrix(self.right) * solution))
        if sample(self.phases, w) != pairs:
            raise ArithmeticError("Reconstructed weights fail direct evaluation")
        return w

    def recover(self, readings):
        """Require both attainability and uniqueness."""
        w = self.solve(readings)
        if self.kernel:
            raise ValueError("Multiple integral weight vectors give this record")
        return w


def analyse(phases):
    """Dense exact chart for at most 12 axes and 64 complex measurements."""
    rows = _schedule(phases)
    m, n = len(rows), len(rows[0])
    if n > 12 or m > 64:
        raise ValueError("Dense charts support up to 12 axes and 64 samples")
    a, b = channels(rows)
    d, u, v = smith_normal_decomp(_matrix(a, b), domain=ZZ)
    result = ShellChart(rows, _rows(u), _rows(v), tuple(int(x) for x in d.diagonal() if x))
    if not result.verify() or len(result.factors) != a.rank() + b.rank():
        raise ArithmeticError("Invalid decomposition or rank")
    if not result.kernel and result.index != 2**n * excess(rows):
        raise ArithmeticError("Channel indices disagree with Smith factors")
    return result


def minimal(n):
    """Fewest samples, attaining the smallest possible image index."""
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive dimension")
    if n == 1:
        return ((0,), (1,))
    return tuple(tuple(int(i > j or (i == 0 and j == n-1)) for j in range(n))
                 for i in range(n))


def main():
    for n in (1, 2, 3, 5):
        phases = minimal(n)
        chart = analyse(phases)
        w = tuple(range(-n, n))
        print(n, "axes,", len(phases), "samples,", chart.factors,
              "recovered", chart.recover(sample(phases, w)))


if __name__ == "__main__":
    main()
