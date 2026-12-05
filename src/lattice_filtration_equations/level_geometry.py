"""XCIII: exact finite level structures on Euclidean lattices.

All matrices use coefficient columns. Labels are canonical representatives
of Z^n/H Z^n for the column Hermite normal form H of the supplied kernel.
This is classical quotient geometry, not an isometry discovery algorithm.
"""
from dataclasses import dataclass
from itertools import islice, product
from math import prod
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form
from .transformations import Lattice, LatticeMap


def _vector(values, n):
    v = tuple(islice(values, n+1))
    if len(v) != n or any(type(x) is not int for x in v):
        raise ValueError("Expected native integer coefficient vector")
    return v


def _matrix(values, n):
    rows = tuple(_vector(row,n) for row in islice(values,n+1))
    if len(rows) != n:
        raise ValueError("Expected a square integer matrix")
    return rows


def _native(m):
    return tuple(tuple(int(m[i,j]) for j in range(m.cols))
                 for i in range(m.rows))


def _matvec(a, x):
    return tuple(sum(c*v for c,v in zip(row,x)) for row in a)


def _identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


@dataclass(frozen=True)
class LevelStructure:
    """Surjection onto the quotient by a full-rank supplied integer kernel.

    Arbitrary finite-index kernels are supported within the rank limit;
    labels are not assumed to be componentwise residues or invariant factors.
    """
    lattice: Lattice
    kernel: tuple

    def __post_init__(self):
        if not isinstance(self.lattice,Lattice) or not 1 <= self.lattice.rank <= 64:
            raise ValueError("Expected a lattice of rank from 1 to 64")
        n = self.lattice.rank
        a = Matrix(_matrix(self.kernel,n))
        h = hermite_normal_form(a)
        if h.shape != (n,n):
            raise ValueError("Level kernel must have full rank")
        if any(h[i,i] <= 0 for i in range(n)):
            raise ArithmeticError("Unexpected Hermite normal form")
        object.__setattr__(self,"kernel",_native(h))

    @property
    def rank(self):
        return self.lattice.rank

    @property
    def order(self):
        return prod(self.kernel[i][i] for i in range(self.rank))

    def label(self, coordinates):
        """Reduce by kernel columns, from last pivot to first."""
        n = self.rank
        x = list(_vector(coordinates,n))
        for j in reversed(range(n)):
            q = x[j] // self.kernel[j][j]
            for i in range(j+1):
                x[i] -= q*self.kernel[i][j]
        return tuple(x)

    def equivalent(self, x, y):
        return self.label(x) == self.label(y)

    def add(self, x, y):
        x,y = _vector(x,self.rank),_vector(y,self.rank)
        return self.label(a+b for a,b in zip(x,y))

    def representatives(self, *, max_labels=4096):
        """All canonical labels, only under an explicit enumeration budget."""
        if type(max_labels) is not int or max_labels < 1:
            raise ValueError("Expected a positive label budget")
        if self.order > max_labels:
            raise ValueError("Quotient exceeds label budget")
        return product(*(range(self.kernel[i][i]) for i in range(self.rank)))

    def kernel_lattice(self, *, name="level-kernel"):
        h = Matrix(self.kernel)
        from fractions import Fraction
        g = h.T*Matrix(self.lattice.gram)*h
        return Lattice(name,tuple(tuple(Fraction(int(x.p),int(x.q)) for x in row)
                                  for row in g.tolist()))

    def automorphism(self, lift):
        """Check a supplied integer lift of a quotient-group automorphism."""
        return LevelAction(self,lift)

    def induced_isometry(self, matrix):
        """Check a lattice isometry and the induced automorphism on labels."""
        a = _matrix(matrix,self.rank)
        m = LatticeMap(self.lattice,self.lattice,a)
        if not m.is_isometric_isomorphism:
            raise ValueError("Supplied map is not an integral lattice isometry")
        return self.automorphism(a)

    def coefficient_crystal(self, *, max_labels=4096):
        """Periodic labeled motif in the coefficient chart, not a physical metric embedding."""
        from .geometry import Site, Vector, geometric_from_operator
        from .crystal import PeriodicCrystal
        _,_,C = geometric_from_operator(self.rank)
        motif = C(*(Site("level:"+",".join(map(str,x)),Vector(x))
                    for x in self.representatives(max_labels=max_labels)))
        periods = tuple(tuple(self.kernel[i][j] for i in range(self.rank))
                        for j in range(self.rank))
        return PeriodicCrystal(motif,periods)


@dataclass(frozen=True)
class LevelAction:
    """Automorphism with canonical reduced images of the standard generators."""
    level: LevelStructure
    images: tuple

    def __post_init__(self):
        if not isinstance(self.level,LevelStructure):
            raise TypeError("Expected a LevelStructure")
        n = self.level.rank
        h = Matrix(self.level.kernel)
        a = Matrix(_matrix(self.images,n))
        # Descent is precisely A H Z^n contained in H Z^n.
        if any(x.q != 1 for x in h.inv()*a*h):
            raise ValueError("Lift does not preserve the level kernel")
        # Surjectivity on the quotient iff the columns of [A H] span Z^n.
        if hermite_normal_form(a.row_join(h)) != eye(n):
            raise ValueError("Lift is not surjective on the quotient")
        cols = [self.level.label(int(a[i,j]) for i in range(n)) for j in range(n)]
        object.__setattr__(self,"images",tuple(tuple(cols[j][i] for j in range(n))
                                               for i in range(n)))

    def apply(self, coordinates):
        return self.level.label(_matvec(self.images,_vector(coordinates,self.level.rank)))

    @property
    def is_identity(self):
        return self == self.level.automorphism(_identity(self.level.rank))

    def then(self, other):
        """Apply self then other; both actions must use the same level."""
        if not isinstance(other,LevelAction) or self.level != other.level:
            raise ValueError("Actions must use the same level structure")
        return self.level.automorphism(_native(Matrix(other.images)*Matrix(self.images)))


def main():
    level = LevelStructure(Lattice("square",((1,0),(0,1))),((2,1),(0,2)))
    reflection = level.induced_isometry(((-1,0),(0,1)))
    print("order:",level.order,"labels:",tuple(level.representatives()))
    print("reflection:",reflection.apply((0,1)), "identity:",reflection.is_identity)
    assert reflection.then(reflection).is_identity


if __name__ == "__main__":
    main()
