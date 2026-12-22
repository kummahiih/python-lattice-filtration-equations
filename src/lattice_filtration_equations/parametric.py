"""Restricted exact parametric certificates for K tensor A2.

Symbolic identities are rational-function identities, not sampled matrix
equalities. Domains and slope conditions are explicit; no general
symbolic inequality solver is claimed.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import combinations
from functools import reduce
from operator import mul

from sympy import ImmutableMatrix, Rational, symbols, cancel, kronecker_product
from category_equations import from_operator
from .coupled_examples import FlagCertificate, block_gram, certify_flag
from .transformations import Lattice, LatticeMap, change_basis, prefix_inclusion
from .symbolic_maps import atom, linear_sum, prove_equal
from .metric_derivation import expand_pullback
from .collective import select_branches
from .discovery import discover_block_flag

H = ((2, 1), (1, 2))


def _normal(m):
    return ImmutableMatrix(m.applyfunc(cancel))


def _same(a, b):
    return a.shape == b.shape and _normal(a-b).is_zero_matrix is True


def _exact(value):
    if type(value) not in (int, F):
        raise ValueError("Expected integer or Fraction parameters")
    return native_fraction(value)


def _fraction(value):
    n, d = cancel(value).as_numer_denom()
    if not (n.is_Integer and d.is_Integer):
        raise ValueError("Not a rational specialization")
    return F(int(n), int(d))


@dataclass(frozen=True)
class Family:
    parameters: tuple
    coordinate: ImmutableMatrix
    basis: ImmutableMatrix  # columns, in component coordinates
    pivots: tuple
    kind: str

    @property
    def adapted(self):
        return _normal(self.basis.T*self.coordinate*self.basis)

    @property
    def diagonal_terms(self):
        c = self.basis[:, 0]
        return tuple(cancel(c[i]**2*self.coordinate[i,i]) for i in range(len(c)))

    @property
    def cross_terms(self):
        c = self.basis[:, 0]
        return tuple(cancel(2*c[i]*c[j]*self.coordinate[i,j])
                     for i,j in combinations(range(len(c)),2))

    @property
    def quotient_determinants(self):
        return tuple(cancel(3*d*d) for d in self.pivots)

    def verify_identities(self):
        """Check exact pullback and successive scalar Schur identities.

        The nonzero-pivot assumption is supplied by the explicit positive
        domain. Each scalar Schur complement tensors with H since H is
        invertible. This method checks identities, not positivity.
        """
        if (not isinstance(self.basis,ImmutableMatrix) or not isinstance(self.coordinate,ImmutableMatrix)
                or self.basis.rows!=self.basis.cols or self.coordinate.shape!=self.basis.shape
                or type(self.pivots) is not tuple or len(self.pivots)!=self.basis.rows
                or not self.pivots or any(x.is_Integer is not True for x in self.basis)
                or abs(self.basis.det())!=1):
            return False
        if not _same(self.coordinate, self.coordinate.T):
            return False
        c = self.basis[:, 0]
        if cancel(sum(self.diagonal_terms)+sum(self.cross_terms)
                  - self.pivots[0]) != 0:
            return False
        h = ImmutableMatrix(H)
        # Universal pullback identity in full coefficient coordinates.
        inclusion = kronecker_product(c, ImmutableMatrix.eye(2))
        if not _same(inclusion.T*kronecker_product(self.coordinate,h)*inclusion,
                     self.pivots[0]*h):
            return False
        m = self.adapted
        for p in self.pivots:
            if cancel(m[0,0]-p) != 0:
                return False
            if m.rows > 1:
                m = _normal(m[1:,1:] - m[1:,:1]*m[:1,1:]/p)
        return True

    def specialize(self, *values):
        """Check the domain, then independently certify the concrete flag."""
        if not self.verify_identities():
            raise ValueError("Incomplete or nonintegral symbolic family")
        values = tuple(map(_exact, values))
        if len(values) != len(self.parameters):
            raise ValueError("Wrong number of parameters")
        if self.kind == "equal":
            a,t = values
            if not (a > 0 and 0 <= t < a):
                raise ValueError("Require a>0 and 0<=t<a")
        elif self.kind == "collective":
            if not all(v > 0 for v in values[:3]):
                raise ValueError("Require positive LDL pivots")
        else:
            raise ValueError("Unknown parameter domain")
        sub = dict(zip(self.parameters, (Rational(v.numerator,v.denominator)
                                         for v in values)))
        k = tuple(tuple(_fraction(x.subs(sub)) for x in row)
                  for row in self.coordinate.tolist())
        pivots = tuple(_fraction(x.subs(sub)) for x in self.pivots)
        if not all(p > 0 for p in pivots):
            raise AssertionError("Positive domain produced a nonpositive pivot")
        # Existing certifier takes ROWS of integral coefficient vectors.
        b = kronecker_product(self.basis, ImmutableMatrix.eye(2))
        basis = tuple(tuple(int(x) for x in row) for row in b.T.tolist())
        ranks = tuple(range(0,2*len(pivots)+1,2))
        flag = certify_flag(block_gram(k),basis,ranks)
        expected = tuple(block_gram(((p,),)) for p in pivots)
        if tuple(q.gram for q in flag.quotients) != expected:
            raise AssertionError("Symbolic and concrete quotient metrics disagree")
        if not all(q.semistable for q in flag.quotients):
            raise AssertionError("A positive A2 multiple must be semistable")
        if flag.canonical != all(a<b for a,b in zip(pivots,pivots[1:])):
            raise AssertionError("Slope comparisons disagree")
        return Specialization(self, flag, pivots)


def equal_components(sign=1):
    """K=[[a,sign*t],[sign*t,a]], a>0, 0<=t<a; t=abs(b)."""
    if type(sign) is not int or sign not in (-1,1):
        raise ValueError("Expected coupling sign +1 or -1")
    a,t = symbols("a t", real=True)
    return Family((a,t), ImmutableMatrix([[a,sign*t],[sign*t,a]]),
                  ImmutableMatrix([[1,0],[-sign,1]]),
                  (2*(a-t),(a+t)/2), "equal")


def collective_components():
    """Three-component LDL family in the basis (e1+e2+e3,e2,e3).

    p,q,r>0; x,y,z arbitrary. All are rational at specialization.
    """
    p,q,r,x,y,z = symbols("p q r x y z", real=True)
    b = ImmutableMatrix([[1,0,0],[1,1,0],[1,0,1]])
    l = ImmutableMatrix([[1,0,0],[x,1,0],[y,z,1]])
    d = ImmutableMatrix.diag(p,q,r)
    k = _normal(b.inv().T*l*d*l.T*b.inv())
    return Family((p,q,r,x,y,z),k,b,(p,q,r),"collective")


@dataclass(frozen=True)
class Specialization:
    family: Family
    flag: object
    pivots: tuple

    @property
    def canonical_ranks(self):
        """Merge ties by the equal-slope extension theorem.

        None means this adapted flag is inconclusive, NOT semistability.
        Strictly increasing or weakly increasing pivots are sufficient.
        """
        if not self.verify():
            raise ValueError("Invalid specialization evidence")
        if any(a>b for a,b in zip(self.pivots,self.pivots[1:])):
            return None
        return (0,) + tuple(2*i for i in range(1,len(self.pivots))
                            if self.pivots[i-1]<self.pivots[i]) + (2*len(self.pivots),)

    def verify(self):
        """Bind every scalar pivot to its actual projected A2 block."""
        try:
            if (type(self.family) is not Family or not self.family.verify_identities()
                    or type(self.flag) is not FlagCertificate or not self.flag.verify()
                    or type(self.pivots) is not tuple or not self.pivots
                    or any(type(p) not in (int,F) or p<=0 for p in self.pivots)
                    or len(self.pivots)!=len(self.family.pivots)
                    or self.flag.ranks!=tuple(range(0,2*len(self.pivots)+1,2))):
                return False
            b=kronecker_product(self.family.basis,ImmutableMatrix.eye(2))
            expected_basis=tuple(tuple(int(x) for x in row) for row in b.T.tolist())
            return (self.flag.basis==expected_basis
                    and tuple(q.gram for q in self.flag.quotients)==tuple(
                        block_gram(((p,),)) for p in self.pivots)
                    and all(q.semistable for q in self.flag.quotients))
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False

    def chain(self):
        ranks = self.canonical_ranks
        if ranks is None:
            raise ValueError("No canonical flag certified by this family")
        _,_,C = from_operator(lambda a,b: None)
        return reduce(mul,(C("L"+str(r)) for r in ranks))

    def typed_pullback(self):
        """Specialized typed-map witness, separate from universal identity."""
        if not self.verify():
            raise ValueError("Invalid specialization evidence")
        g = Lattice("L", self.flag.gram)
        b = tuple(zip(*self.flag.basis))
        change = change_basis(g,b,"adapted")
        inc = prefix_inclusion(change.source,2,"W")
        n = len(self.pivots)
        c = self.family.basis[:,0]
        maps = []
        for i in range(n):
            matrix = tuple(tuple(int(c[i]) if j//2==i and j%2==k else 0
                                 for k in range(2)) for j in range(2*n))
            maps.append(atom("f"+str(i+1),LatticeMap(inc.source,g,matrix)))
        expanded = linear_sum(*maps)
        adapted = atom("i",inc).then(atom("b",change))
        proof = expand_pullback(expanded)
        if not (prove_equal(expanded,adapted) and proof.verify()
                and proof.result == self.flag.quotients[0].gram):
            raise AssertionError("Typed metric witness failed")
        return expanded, adapted, proof

    def selection(self):
        """Actual graph selection for a certified first rank-two stage."""
        if self.canonical_ranks is None or self.canonical_ranks[1] != 2:
            raise ValueError("No certified first rank-two stage")
        labels = tuple("U"+str(i+1) for i in range(len(self.pivots)))
        return select_branches(labels+("W",),("W",))


def main():
    for sign in (1,-1):
        family = equal_components(sign)
        assert family.verify_identities()
        for t in (F(1,2),F(3,5),F(3,4)):
            case = family.specialize(1,t)
            print("sign",sign,"|b|/a",t,"pivots",case.pivots,
                  "canonical ranks",case.canonical_ranks)
            if case.canonical_ranks:
                print(case.chain())
    family = collective_components()
    assert family.verify_identities()
    case = family.specialize(1,4,F(39,4),1,0,F(1,4))
    print("collective",case.chain(),case.flag.quotients)
    f,g,metric = case.typed_pullback()
    print(f,g,metric.multiples_of(H))
    for support in (2,3):
        result = discover_block_flag(case.flag.gram,max_candidates=1000,max_support=support)
        print("support",support,result.stop_reason,result.examined)
    selection = case.selection()
    from .saturation import saturate
    from .semantics import context_equal
    for mode in ("plain","intersection","lattice"):
        result = saturate(selection.selection,mode=mode,structural=True,
                          max_rounds=2,max_nodes=1000)
        assert result.verify() and context_equal(result.expression,selection.target)
        print(mode,result.cost,result.expression)


if __name__ == "__main__":
    main()
