"""XCII: exact rank-two algebraic embedding and trace geometry.

Elements are pairs (a,b) representing a+b sqrt(d), not integral-basis
coordinates. No general number field, ideal discovery or window solver.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from math import isqrt
from itertools import islice


def _pair(values):
    v = tuple(islice(values, 3))
    if len(v) != 2 or any(type(x) not in (int, F) for x in v):
        raise ValueError("Expected two exact rational coordinates")
    return tuple(map(native_fraction, v))


def _basis(values):
    b = tuple(_pair(x) for x in islice(values, 3))
    if len(b) != 2 or b[0][0]*b[1][1] == b[0][1]*b[1][0]:
        raise ValueError("Expected two independent field elements")
    return b


@dataclass(frozen=True)
class QuadraticGeometry:
    """Squarefree integer radicand with bounded elementary validation."""
    d: int

    def __post_init__(self):
        d = self.d
        if type(d) is not int or d in (0, 1) or abs(d) > 1_000_000:
            raise ValueError("Expected nontrivial radicand of magnitude at most 1000000")
        if any(d % (k*k) == 0 for k in range(2, isqrt(abs(d))+1)):
            raise ValueError("Radicand must be squarefree")

    @property
    def integral_basis(self):
        return ((F(1), F(0)), (F(1,2), F(1,2)) if self.d % 4 == 1
                else (F(0), F(1)))

    @property
    def discriminant(self):
        return self.d if self.d % 4 == 1 else 4*self.d

    def multiply(self, x, y):
        a,b = _pair(x)
        c,e = _pair(y)
        return a*c+self.d*b*e, a*e+b*c

    def conjugate(self, x):
        a,b = _pair(x)
        return a,-b

    def trace(self, x):
        a,_ = _pair(x)
        return 2*a

    def norm(self, x):
        a,b = _pair(x)
        return a*a-self.d*b*b

    def embedding(self, x):
        """Real coordinates in the all-embeddings Euclidean convention."""
        from sympy import Rational, sqrt
        a,b = map(Rational, _pair(x))
        if self.d > 0:
            s = sqrt(self.d)
            return a+b*s, a-b*s
        return sqrt(2)*a, sqrt(-2*self.d)*b

    def trace_matrix(self, basis=None):
        b = self.integral_basis if basis is None else _basis(basis)
        return tuple(tuple(self.trace(self.multiply(x,y)) for y in b) for x in b)

    def _weight(self, weight):
        a,b = _pair(weight)
        if a <= 0 or (self.d > 0 and a*a <= self.d*b*b) or (self.d < 0 and b):
            raise ValueError("Weight must be positive at every real place or positive rational in the imaginary case")
        return a,b

    def gram(self, basis=None, *, weight=(1,0)):
        """Weighted Euclidean Gram; real weights are a +/- b sqrt(d)."""
        w = self._weight(weight)
        basis = self.integral_basis if basis is None else _basis(basis)
        return tuple(tuple(self.trace(self.multiply(w, self.multiply(
            x, y if self.d > 0 else self.conjugate(y))))
            for y in basis) for x in basis)

    def lattice(self, basis=None, *, weight=(1,0), name="quadratic"):
        from .transformations import Lattice
        return Lattice(name, self.gram(basis, weight=weight))

    def principal_basis(self, generator):
        """Basis of the principal fractional ideal generator * O_K."""
        g = _pair(generator)
        if not any(g):
            raise ValueError("Generator must be nonzero")
        return tuple(self.multiply(g,x) for x in self.integral_basis)

    def trace_dual_basis(self, basis=None):
        """Dual under the bilinear field trace, not the Euclidean metric."""
        b = self.integral_basis if basis is None else _basis(basis)
        (a,c),(_,e) = self.trace_matrix(b)
        det = a*e-c*c
        inverse = ((e/det,-c/det),(-c/det,a/det))
        return tuple(tuple(sum(inverse[i][j]*b[j][k] for j in range(2))
                           for k in range(2)) for i in range(2))

    def metric_dual_basis(self, basis=None, *, weight=(1,0)):
        """Geometric dual, with the same weighted metric as the input."""
        w = self._weight(weight)
        winv = tuple(x/self.norm(w) for x in self.conjugate(w))
        return tuple(self.multiply(winv, x if self.d > 0 else self.conjugate(x))
                     for x in self.trace_dual_basis(basis))

    def canonical_integral_ranks(self):
        """Unweighted maximal order only; proof in doc/quadratic-geometry.md."""
        return (0,1,2) if abs(self.discriminant) > 4 else (0,2)


def main():
    for d in (2,5,-1,-3,-7):
        model = QuadraticGeometry(d)
        print(d, model.discriminant, model.gram(), model.canonical_integral_ranks())
    model = QuadraticGeometry(2)
    assert model.lattice(weight=(2,1)).det_squared == 16


if __name__ == "__main__":
    main()
