"""Complete filtration of K tensor A2 for every positive rational binary K.

The mathematical proof (including the semistable case) is in
doc/unequal-family-classification.md. No bounded search is used.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from sympy import ImmutableMatrix, symbols, expand
from category_equations import from_operator
from .coupled_examples import block_gram, certify_flag
from .dual_examples import RationalStage, rational_filtration
from .semantics import context_equal


def _exact(x):
    if type(x) not in (int, F):
        raise ValueError("Expected integer or Fraction parameters")
    return native_fraction(x)


def verify_universal_identities():
    """Polynomial identities, with no numerical parameter substitution."""
    a,b,c,x,y,z,w = symbols("a b c x y z w", real=True)
    k = ImmutableMatrix([[a,b],[b,c]])
    g = ImmutableMatrix(block_gram(k.tolist()))
    j = ImmutableMatrix([[0,-1],[1,1]])
    r = ImmutableMatrix.diag(j,j)
    p,q = ImmutableMatrix([x,y]),ImmutableMatrix([z,w])
    v = ImmutableMatrix([x,z,y,w])
    norm = lambda t: (t.T*k*t)[0]
    gram = ImmutableMatrix.hstack(v,r*v)
    n = (v.T*g*v)[0]
    zero = lambda m: m.applyfunc(expand).is_zero_matrix is True
    return (zero(r.T*g*r-g)
            and zero(r*r-r+ImmutableMatrix.eye(4))
            and expand(n-norm(p)-norm(q)-norm(p+q))==0
            and zero(2*gram.T*g*gram-n*ImmutableMatrix([[2,1],[1,2]]))
            and expand(g.det()-9*(a*c-b*b)**2)==0)


@dataclass(frozen=True)
class UnequalClassification:
    k: tuple
    component_stages: tuple

    @property
    def gram(self):
        return block_gram(self.k)

    @property
    def determinant(self):
        a,b = self.k[0]
        c = self.k[1][1]
        return a*c-b*b

    @property
    def canonical_ranks(self):
        return tuple(2*s.rank for s in self.component_stages)

    @property
    def basis(self):
        return block_gram(self.component_stages[-1].basis, ((1,0),(0,1)))

    @property
    def canonical_flag(self):
        """Independent low-rank certificate for the strict case only."""
        if self.canonical_ranks == (0,4):
            return None
        return certify_flag(self.gram,self.basis,(0,2,4))

    @property
    def quotient_determinants(self):
        return tuple(3**s.quotient_rank*s.quotient_det_squared**2
                     for s in self.component_stages[1:])

    def verify(self):
        """Replay the binary component classification and strict tensor flag."""
        try:
            if (type(self.k) is not tuple or len(self.k)!=2
                    or any(type(row) is not tuple or len(row)!=2
                           or any(type(x) not in (int,F) for x in row) for row in self.k)
                    or type(self.component_stages) is not tuple
                    or any(type(s) is not RationalStage or type(s.basis) is not tuple
                           or any(type(row) is not tuple or any(type(x) is not int for x in row)
                                  for row in s.basis)
                           or type(s.det_squared) not in (int,F)
                           or type(s.quotient_rank) is not int
                           or (s.quotient_det_squared is not None
                               and type(s.quotient_det_squared) not in (int,F))
                           for s in self.component_stages)
                    or self.component_stages!=rational_filtration(self.k)):
                return False
            flag=self.canonical_flag
            return (flag is None or (flag.canonical
                    and tuple(q.det_squared for q in flag.quotients)==self.quotient_determinants))
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError,NotImplementedError):
            return False

    def diagram(self):
        if not self.verify():
            raise ValueError("Invalid unequal-family classification")
        # W is the actual lifted first component stage, when present.
        I,O,C = from_operator(lambda a,b: None)
        direct = C("Z")*C("L")
        if self.canonical_flag is None:
            return direct,direct
        family = C("Z")*(C("W")+I)*C("L")
        selected = family-direct+C("Z")*O+O*C("L")
        target = C("Z")*C("W")*C("L")
        if not context_equal(selected,target):
            raise AssertionError("Graph boundary repair failed")
        return selected,target


def classify_unequal(a,b,c):
    """Classify K=[[a,b],[b,c]] tensor H, for exact rational parameters."""
    a,b,c = map(_exact,(a,b,c))
    if not (a>0 and a*c>b*b):
        raise ValueError("Require a>0 and a*c>b*b")
    k = ((a,b),(b,c))
    result = UnequalClassification(k,rational_filtration(k))
    if not result.verify():
        raise AssertionError("Independent strict flag certificate failed")
    return result


def main():
    from .discovery import discover_block_flag
    from .saturation import saturate
    assert verify_universal_identities()
    for params in ((3,2,4),(1,-2,5),(4,-8,17),(4,8,17),(1,F(1,3),3)):
        case = classify_unequal(*params)
        expression,target = case.diagram()
        control = discover_block_flag(case.gram,max_candidates=1000,max_support=2)
        print(params,case.canonical_ranks,case.basis,
              case.quotient_determinants,"bounded control",control.found,control.examined)
        for mode in ("plain","intersection","lattice"):
            result = saturate(expression,mode=mode,structural=True,
                              max_rounds=2,max_nodes=1000)
            assert result.verify() and context_equal(result.expression,target)
            print(mode,result.cost,result.expression)


if __name__=="__main__":
    main()
