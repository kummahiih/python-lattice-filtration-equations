"""Exact octagonal and pentagonal cut-and-project point models.

The finite samples use coefficient boxes, not exhaustive physical balls.
The parent lattice has rank four in both cases. Window membership is
decided by integer arithmetic in a real quadratic field; no floating
point tolerance or untrusted expression parser is used.
"""
from dataclasses import dataclass
from itertools import product
from math import prod
from sympy import Matrix, Rational, sqrt, cos, sin, pi
from .geometry import Vector, geometric_from_operator, l, _scalar, _normal


def _add(x,y):
    return x[0]+y[0],x[1]+y[1]


def _neg(x):
    return -x[0],-x[1]


def _mul(x,y,D):
    a,b=x
    c,d=y
    return a*c+D*b*d,a*d+b*c


def _sign(x,D):
    """Sign of a+b*sqrt(D), with integer a,b and nonsquare positive D."""
    a,b=x
    if a==0:
        return (b>0)-(b<0)
    if b==0 or (a>0)==(b>0):
        return (a>0)-(a<0)
    q=a*a-D*b*b
    return ((q>0)-(q<0))*((a>0)-(a<0))


def _le(x,y,D):
    return _sign(_add(y,_neg(x)),D)>=0


def _abs(x,D):
    return _neg(x) if _sign(x,D)<0 else x


def _oct_coords(n,internal=False):
    a,b,c,d=n
    if internal:
        return (2*a,d-b),(-2*c,b+d)
    return (2*a,b-d),(2*c,b+d)


def _pent_coords(n,internal=False):
    if internal:
        n=tuple(n[(3*k)%5] for k in range(5))
    a,b,c,d,e=n
    return (4*a-b-c-d-e,b+e-c-d),(b-e+2*(c-d),b-e)


def _pent_norm(n,internal=False):
    X,Y=_pent_coords(n,internal)
    xx=_mul(X,X,5)
    yy=_mul(_mul(Y,Y,5),(5,-1),5)
    # x=X/4 and y=Y*sin(pi/5)/2; sin(pi/5)^2=(5-sqrt(5))/8.
    return _add(_add(xx,xx),yy)


def _value(x,D):
    return x[0]+x[1]*sqrt(D)


@dataclass(frozen=True)
class CutProject:
    """A fixed rank-four parent, physical/internal planes and closed window.

    octagonal: Z^4, canonical projected cube (regular octagon).
    pentagonal: A4 in Z^5, sum-zero coefficients, circular internal window
    of radius one. This is a fivefold model set, not a Penrose tiling claim.
    """
    kind: str

    def __post_init__(self):
        if self.kind not in ("octagonal","pentagonal"):
            raise ValueError("unknown cut-and-project model")

    @property
    def parent_basis(self):
        if self.kind=="octagonal":
            return tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
        return tuple(tuple(int(i==j)-int(j==4) for j in range(5)) for i in range(4))

    def _coefficients(self,n):
        n=tuple(n)
        size=4 if self.kind=="octagonal" else 5
        if len(n)!=size or any(type(v) is not int for v in n):
            raise ValueError("expected integer parent coordinates")
        if size==5 and sum(n)!=0:
            raise ValueError("A4 coordinates must sum to zero")
        return n

    def projection(self,n,*,internal=False):
        """Exact two-dimensional coordinates, in unit-step convention."""
        n=self._coefficients(n)
        if self.kind=="octagonal":
            X,Y=_oct_coords(n,internal)
            return Vector((_value(X,2)/2,_value(Y,2)/2))
        X,Y=_pent_coords(n,internal)
        return Vector((_value(X,5)/4,_value(Y,5)*sin(pi/5)/2))

    def accepts(self,n):
        n=self._coefficients(n)
        if self.kind=="pentagonal":
            return _le(_pent_norm(n,True),(32,0),5)
        X,Y=_oct_coords(n,True)
        return (all(_le(_abs(v,2),(1,1),2) for v in (X,Y)) and
                all(_le(_abs(v,2),(2,1),2) for v in (_add(X,Y),_add(X,_neg(Y)))))

    def indices(self,radius,*,max_candidates=1_000_000):
        """Yield accepted integer coordinates in a symmetry-invariant box."""
        if type(radius) is not int or radius<0:
            raise ValueError("radius must be a nonnegative integer")
        if type(max_candidates) is not int or max_candidates<1:
            raise ValueError("max_candidates must be a positive integer")
        if (2*radius+1)**4>max_candidates:
            raise ValueError("coefficient box exceeds candidate budget")
        for n in product(range(-radius,radius+1),repeat=4):
            if self.kind=="pentagonal":
                last=-sum(n)
                if abs(last)>radius:
                    continue
                n=(*n,last)
            if self.accepts(n):
                yield n

    def points(self,radius,*,max_candidates=1_000_000):
        for n in self.indices(radius,max_candidates=max_candidates):
            yield self.projection(n)

    def as_term(self,radius,*,label=None,max_candidates=1_000_000):
        """A finite ordinary category term with optional common site label."""
        _,_,C=geometric_from_operator(2)
        term=C(*self.points(radius,max_candidates=max_candidates))
        return term if label is None else l(term,label)

    def rotate_index(self,n):
        n=self._coefficients(n)
        return ((-n[-1],*n[:-1]) if self.kind=="octagonal" else (n[-1],*n[:-1]))

    def rotation_matrix(self):
        """Integral parent automorphism in the ordered parent basis."""
        return Matrix.hstack(*(Matrix(self.rotate_index(v)[:4]) for v in self.parent_basis))

    def parent_gram(self,physical_weight=1,internal_weight=1):
        """Positive weighted orthogonal-split Gram in the parent basis.

        Normalization makes equal unit weights give the ordinary Z4/A4
        metric. The two weights multiply squared lengths, not lengths.
        """
        a,b=map(_scalar,(physical_weight,internal_weight))
        if a.is_positive is not True or b.is_positive is not True:
            raise ValueError("both metric weights must be provably positive")
        if self.kind=="octagonal":
            scale=Rational(1,2)
            angle=pi/4
            multiplier=3
        else:
            scale=Rational(2,5)
            angle=2*pi/5
            multiplier=2
        n=len(self.parent_basis[0])
        def entry(u,v):
            return _normal(scale*sum(u[i]*v[j]*(a*cos((i-j)*angle)+
                          b*cos(multiplier*(i-j)*angle))
                          for i in range(n) for j in range(n)))
        basis=self.parent_basis
        return Matrix(4,4,lambda i,j:entry(basis[i],basis[j])).as_immutable()

    def canonical_parent_ranks(self,physical_weight=1,internal_weight=1):
        """Certified semistability by irreducible rational rotation symmetry.

        A proper canonical stage would span a proper rational invariant
        subspace. The characteristic polynomial is irreducible over Q;
        no such subspace exists. This is not a general rank-four solver.
        """
        G=self.parent_gram(physical_weight,internal_weight)
        U=self.rotation_matrix()
        if abs(U.det())!=1 or not U.charpoly().as_poly().is_irreducible:
            raise ArithmeticError("parent symmetry is not irreducible unimodular")
        if any(_normal(v)!=0 for v in U.T*G*U-G):
            raise ArithmeticError("parent rotation does not preserve the metric")
        return (0,4)


def quasicrystal(kind="octagonal"):
    """Construct a symbolic cut-and-project model without enumerating points."""
    return CutProject(kind)
