"""Exact period filtrations in ranks 1-3 and replay of paired parent flags.

The algorithm uses all-rank minimum squared covolumes and the strict
canonical polygon criterion (XLI, XXXVI). Rank two in rank three is
computed from the shortest vector of the dual, not a coordinate-plane
heuristic. The finite SVP box is certified and subject to an explicit
budget. Nothing about the atomic motif or the maximal translation
symmetry group is inferred from its supplied periods.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import product
from math import gcd, isqrt, lcm, prod

from sympy import Matrix, Rational
from .dual_examples import RationalStage, inverse, determinant, restricted_gram
from .transformations import Lattice
from .geometry import Vector, _normal
from .crystal import PeriodicCrystal, p


def _units(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def _rational(value):
    # No string parsing, floating point or uncertain symbolic comparisons.
    if type(value) in (int, F):
        return native_fraction(value)
    if isinstance(value, Rational):
        return F(int(value.p), int(value.q))
    raise TypeError("expected an exact rational Gram entry")


def _shortest(g, max_candidates):
    """Return shortest primitive coefficient vector and squared norm.

    Coordinate bound: x_i^2 <= q(x)*(G^-1)_ii by Cauchy-Schwarz.
    A coordinate unit gives the initial upper bound U. Clear the
    denominators once for integer arithmetic in the box.
    """
    n = len(g)
    upper = min(g[i][i] for i in range(n))
    dual = inverse(g)
    bounds = tuple(isqrt((upper*dual[i][i]).numerator //
                         (upper*dual[i][i]).denominator) for i in range(n))
    count = prod(2*b+1 for b in bounds)
    if count > max_candidates:
        raise ValueError(f"certified shortest-vector box has {count} candidates; budget {max_candidates}")
    den = lcm(*(v.denominator for row in g for v in row))
    h = tuple(tuple(int(x*den) for x in row) for row in g)
    best = int(upper*den)
    witness = _units(n)[next(i for i in range(n) if g[i][i] == upper)]
    for x in product(*(range(-b,b+1) for b in bounds)):
        # Sign symmetry and saturation: a shortest nonzero vector is primitive.
        if next((v for v in x if v), 0) <= 0 or gcd(*x) != 1:
            continue
        q = sum(x[i]*h[i][j]*x[j] for i in range(n) for j in range(n))
        if q < best or (q == best and x < witness):
            best, witness = q, x
    return F(best, den), witness


def _bezout(a,b):
    """Return nonnegative gcd and signed Bezout coefficients."""
    x,y,u,v = 1,0,0,1
    while b:
        q = a//b
        a,b = b,a-q*b
        x,u = u,x-q*u
        y,v = v,y-q*v
    return (a,x,y) if a >= 0 else (-a,-x,-y)


def _reduce_row(row):
    """Unimodular integer columns U with primitive row * U = (1,0,...)."""
    n = len(row)
    v = list(row)
    U = [list(r) for r in _units(n)]
    for j in range(1,n):
        a,b = v[0],v[j]
        if b == 0:
            continue
        g,x,y = _bezout(a,b)
        for k in range(n):
            c,d = U[k][0],U[k][j]
            U[k][0],U[k][j] = x*c+y*d, -(b//g)*c+(a//g)*d
        v[0],v[j] = g,0
    if v[0] == -1:
        for k in range(n):
            U[k][0] *= -1
        v[0] = 1
    if tuple(v) != _units(n)[0]:
        raise ArithmeticError("nonprimitive witness")
    return tuple(tuple(r) for r in U)


def _adapted_basis(n, line=None, normal=None):
    if normal is None:
        if line is None:
            return _units(n)
        return tuple(tuple(int(v) for v in r) for r in inverse(_reduce_row(line)))
    # Normal * U = e1: columns 1,2 span its integral kernel, column 0 complements.
    columns = tuple(zip(*_reduce_row(normal)))
    basis = (columns[1],columns[2],columns[0])
    if line is None:
        return basis
    inv = inverse(basis)
    coeff = tuple(sum(line[i]*inv[i][j] for i in range(n)) for j in range(n))
    if coeff[2] != 0 or any(v.denominator != 1 for v in coeff):
        raise ArithmeticError("canonical line and plane are not nested")
    x,y = map(int,coeff[:2])
    g,u,v = _bezout(x,y)
    if g != 1:
        raise ArithmeticError("nonprimitive line in plane")
    return (line,tuple(-v*a+u*b for a,b in zip(basis[0],basis[1])),basis[2])


def _vertices(minima):
    # Degree is -log(det_squared)/2. Remove intermediate vertices when
    # their degree is on/below the chord, using exact integer powers.
    hull = []
    for c in range(len(minima)):
        while len(hull) >= 2:
            a,b = hull[-2:]
            if minima[b]**(c-a) < minima[a]**(c-b)*minima[c]**(b-a):
                break
            hull.pop()
        hull.append(c)
    return tuple(hull)


def _paired_minima(g):
    """All rank minima for adjacent unit-diagonal pairs, or None off this family.

    Two trailing unit lines are a pair of correlation zero. An odd last
    coordinate is a single unit line. See LXXXVII for the product formula.
    """
    n = len(g)
    if not n or any(len(row) != n or row[i] != 1
                    or any(x != 0 and i//2 != j//2 for j,x in enumerate(row))
                    for i,row in enumerate(g)):
        return None
    minima = (F(1),)
    for i in range(0,n,2):
        if i+1 == n:
            block = (F(1),F(1))
        else:
            t = g[i][i+1]
            if t != g[i+1][i] or abs(t) >= 1:
                return None
            block = (F(1),min(F(1),2*(1-abs(t))),1-t*t)
        minima = tuple(min(minima[r-j]*d for j,d in enumerate(block)
                           if 0 <= r-j < len(minima))
                       for r in range(len(minima)+len(block)-1))
    return minima


@dataclass(frozen=True)
class GramFiltration:
    gram: tuple
    rank_minima: tuple
    stages: tuple

    @property
    def vertices(self):
        return tuple(s.rank for s in self.stages)

    def verify(self,*,max_candidates=1_000_000):
        """Replay the rank minima, strict hull and complete saturated flag."""
        try:
            if (type(max_candidates) is not int or max_candidates < 1
                    or type(self.gram) is not tuple
                    or any(type(row) is not tuple or any(type(x) not in (int,F) for x in row)
                           for row in self.gram)
                    or type(self.rank_minima) is not tuple
                    or any(type(x) not in (int,F) for x in self.rank_minima)
                    or type(self.stages) is not tuple
                    or any(type(s) is not RationalStage or type(s.basis) is not tuple
                           or any(type(row) is not tuple or any(type(x) is not int for x in row)
                                  for row in s.basis)
                           or type(s.det_squared) not in (int,F)
                           or type(s.quotient_rank) is not int
                           or (s.quotient_det_squared is not None
                               and type(s.quotient_det_squared) not in (int,F))
                           for s in self.stages)):
                return False
            minima = _paired_minima(self.gram)
            if minima is None:
                return len(self.gram) <= 3 and self == canonical_small_filtration(
                    self.gram,max_candidates=max_candidates)

            # At strict vertices the saturated minimizer is unique. Check
            # attainment by the supplied prefixes, allowing any complement.
            if (self.rank_minima != minima or self.vertices != _vertices(minima)
                    or self.stages[0] != RationalStage((),F(1),None,0)):
                return False
            basis = self.stages[-1].basis
            if abs(determinant(basis)) != 1:
                return False
            for previous,stage in zip(self.stages,self.stages[1:]):
                if (stage.basis != basis[:stage.rank]
                        or stage.det_squared != minima[stage.rank]
                        or determinant(restricted_gram(self.gram,stage.basis)) != stage.det_squared
                        or stage.quotient_rank != stage.rank-previous.rank
                        or stage.quotient_det_squared != minima[stage.rank]/minima[previous.rank]):
                    return False
            return True
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError,NotImplementedError):
            return False


def canonical_small_filtration(matrix, *, max_candidates=1_000_000):
    """Canonical stages for any positive definite rational Gram of rank 1-3.

    Uses the canonical polygon theorem for Euclidean lattices. All
    comparisons and returned certificates are exact. A budget failure
    raises rather than returning a heuristic. Full stage is an adapted
    unimodular basis, so all earlier bases are its saturated prefixes.
    """
    if type(max_candidates) is not int or max_candidates < 1:
        raise ValueError("max_candidates must be a positive integer")
    g = Lattice("period",tuple(tuple(_rational(v) for v in row) for row in matrix)).gram
    n = len(g)
    if n > 3:
        raise NotImplementedError("general period filtration currently supports ranks 1-3")
    det = determinant(g)
    minima = [F(1)]
    line = normal = None
    if n >= 2:
        shortest,line = _shortest(g,max_candidates)
        minima.append(shortest)
    if n == 3:
        shortest_dual,normal = _shortest(inverse(g),max_candidates)
        minima.append(det*shortest_dual)
    minima.append(det)
    vertices = _vertices(minima)
    basis = _adapted_basis(n,line if 1 in vertices[1:-1] else None,
                           normal if 2 in vertices[1:-1] else None)
    if abs(determinant(basis)) != 1:
        raise ArithmeticError("adapted basis not unimodular")
    stages = [RationalStage((),F(1),None,0)]
    for a,b in zip(vertices,vertices[1:]):
        if determinant(restricted_gram(g,basis[:b])) != minima[b]:
            raise ArithmeticError("stage does not attain the certified rank minimum")
        stages.append(RationalStage(basis[:b],minima[b],minima[b]/minima[a],b-a))
    return GramFiltration(g,tuple(minima),tuple(stages))


@dataclass(frozen=True)
class PeriodFiltration:
    periods: tuple
    result: GramFiltration

    @property
    def stages(self):
        return self.result.stages

    @property
    def vertices(self):
        return self.result.vertices

    @property
    def gram(self):
        return self.result.gram

    def verify(self,*,max_candidates=1_000_000):
        """Bind the abstract Gram flag to the actual supplied period vectors."""
        try:
            return (type(self.periods) is tuple and all(type(v) is Vector for v in self.periods)
                    and type(self.result) is GramFiltration and self.result.verify(max_candidates=max_candidates)
                    and self==canonical_period_filtration(self.periods,max_candidates=max_candidates))
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError,NotImplementedError):
            return False

    def stage_periods(self, stage_index):
        """Actual ambient basis vectors of a stage, not coefficient labels."""
        return tuple(Vector(sum(c*v[j] for c,v in zip(row,self.periods))
                            for j in range(len(self.periods[0])))
                     for row in self.stages[stage_index].basis)

    def reciprocal(self, *, max_candidates=1_000_000):
        """Dual in the real period span, using the no-2*pi convention."""
        B = Matrix.hstack(*(Matrix(v) for v in self.periods))
        D = B*(B.T*B).inv()
        return canonical_period_filtration(tuple(tuple(D[:,j]) for j in range(D.cols)),
                                           max_candidates=max_candidates)


def canonical_period_filtration(periods, *, max_candidates=1_000_000):
    periods = tuple(Vector(v) for v in periods)
    if not periods or len({len(v) for v in periods}) != 1:
        raise ValueError("expected nonempty period vectors of one ambient dimension")
    gram = tuple(tuple(_normal(sum(x*y for x,y in zip(a,b))) for b in periods) for a in periods)
    return PeriodFiltration(periods,canonical_small_filtration(gram,max_candidates=max_candidates))


def canonical_crystal_filtration(crystal, *, max_candidates=1_000_000):
    """Apply the exact filtration to the crystal's supplied translation lattice."""
    if not isinstance(crystal,PeriodicCrystal):
        raise TypeError("expected a periodic crystal")
    return canonical_period_filtration(crystal.periods,max_candidates=max_candidates)


def crystal_stage(crystal, stage_index, *, max_candidates=1_000_000):
    """Repeat the same motif along a canonical stage's periods (rank 0 = motif).

    This is a geometric subpattern, not a claim that the entire motif
    lies inside the real span of that stage.
    """
    result = canonical_crystal_filtration(crystal,max_candidates=max_candidates)
    periods = result.stage_periods(stage_index)
    return p(crystal.motif,periods) if periods else crystal.motif
