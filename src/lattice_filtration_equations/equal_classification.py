"""Complete classification of the equal-component A2 family by symmetry.

The geometric argument uses existence and uniqueness of the canonical
filtration and its invariance under integral isometries. See
doc/equal-family-classification.md for the proof excluding other ranks.
No bounded search result is used as evidence of semistability.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from sympy import ImmutableMatrix, symbols, cancel
from category_equations import from_operator
from .coupled_examples import FlagCertificate, block_gram, certify_flag
from .dual_examples import determinant
from .advanced_examples import matmul, transpose
from .semantics import context_equal

SWAP = ((0,0,1,0),(0,0,0,1),(1,0,0,0),(0,1,0,0))
ROTATION = ((0,-1,0,0),(1,1,0,0),(0,0,0,-1),(0,0,1,1))


def _basis(sign):
    # Rows of a unimodular basis with first two rows spanning W_sign.
    return ((1,0,sign,0),(0,1,0,sign),(0,0,1,0),(0,0,0,1))


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected integer or Fraction parameters")
    return native_fraction(value)


def _same(a,b):
    return (a-b).applyfunc(cancel).is_zero_matrix is True


def verify_universal_identities():
    """Exact polynomial identities, independent of specializations."""
    a,b = symbols("a b", real=True)
    g = ImmutableMatrix(block_gram(((a,b),(b,a))))
    s,r = ImmutableMatrix(SWAP),ImmutableMatrix(ROTATION)
    i = ImmutableMatrix.eye(4)
    if not (_same(s.T*g*s,g) and _same(r.T*g*r,g)
            and _same(s*s,i) and _same(s*r,r*s)
            and _same(r*r-r+i,0*i)
            and abs(s.det())==abs(r.det())==1
            and cancel(g.det()-9*(a*a-b*b)**2)==0):
        return False
    for sign in (-1,1):
        basis = ImmutableMatrix(_basis(sign))
        w = basis[:2,:]
        expected = ImmutableMatrix(block_gram(((2*(a+sign*b),),)))
        if not (abs(basis.det())==1
                and _same(w*g*w.T,expected)
                and cancel(4*(a+sign*b)**2-(a*a-b*b)
                           -(a+sign*b)*(3*a+5*sign*b))==0):
            return False
    return True


@dataclass(frozen=True)
class EqualClassification:
    a: F
    b: F
    plus: object
    minus: object

    @property
    def gram(self):
        return self.plus.gram

    @property
    def det_squared(self):
        return determinant(self.gram)

    @property
    def candidate_det_squared(self):
        """Squared covolumes in order W+, W-."""
        return tuple(f.quotients[0].det_squared for f in (self.plus,self.minus))

    @property
    def slope_comparisons(self):
        """Compare candidate slopes with the whole lattice, without logs."""
        d = self.det_squared
        return tuple((w*w>d)-(w*w<d) for w in self.candidate_det_squared)

    @property
    def selected_sign(self):
        """+1 or -1 for a destabilizing eigenspace; 0 for semistability."""
        signs = tuple(s for s,c in zip((1,-1),self.slope_comparisons) if c<0)
        if len(signs)>1:
            raise AssertionError("Two orthogonal eigenspaces cannot both destabilize here")
        return signs[0] if signs else 0

    @property
    def canonical_ranks(self):
        return (0,2,4) if self.selected_sign else (0,4)

    @property
    def canonical_flag(self):
        """Low-rank strict flag when mixed; None for a single rank-four block."""
        return {1:self.plus,-1:self.minus,0:None}[self.selected_sign]

    def verify(self):
        """Check exact arithmetic premises of the symmetry proof.

        The invariant-subspace exclusion and canonical filtration theorem
        are mathematical arguments, not an exhaustive Python enumeration.
        """
        if (type(self.a) not in (int,F) or type(self.b) not in (int,F)
                or type(self.plus) is not FlagCertificate or type(self.minus) is not FlagCertificate
                or not self.plus.verify() or not self.minus.verify()
                or not (self.a>0 and abs(self.b)<self.a)):
            return False
        g = block_gram(((self.a,self.b),(self.b,self.a)))
        if self.gram!=g:
            return False
        if not all(abs(determinant(m))==1 and
                   matmul(transpose(m),matmul(g,m))==g
                   for m in (SWAP,ROTATION)):
            return False
        for sign,flag in ((1,self.plus),(-1,self.minus)):
            if flag!=certify_flag(g,_basis(sign),(0,2,4)):
                return False
        if not all(q.semistable for f in (self.plus,self.minus) for q in f.quotients):
            return False
        expected = 0 if 5*abs(self.b)<=3*self.a else (-1 if self.b>0 else 1)
        return (self.selected_sign==expected
                and (self.canonical_flag is None or self.canonical_flag.canonical))

    def diagram(self):
        """Select the actual inclusion diagram, including the direct case."""
        if not self.verify():
            raise ValueError("Invalid equal-family classification")
        labels = ("U","V","W+","W-")
        selected = {1:"W+",-1:"W-",0:None}[self.selected_sign]
        I,O,C = from_operator(lambda a,b: None)
        family = C("Z")*(C(*labels)+I)*C("L")
        if selected is None:
            rejected = C("Z")*C(*labels)*C("L")
            target = C("Z")*C("L")
        else:
            rejected = C("Z")*(C(*(x for x in labels if x!=selected))+I)*C("L")
            target = C("Z")*C(selected)*C("L")
        expression = family-rejected+C("Z")*O+O*C("L")
        if not context_equal(expression,target):
            raise AssertionError("Graph boundary repair failed")
        return expression,target


def classify_equal(a,b):
    """Classify G=[[a,b],[b,a]] tensor A2 on its full positive domain."""
    a,b = _exact(a),_exact(b)
    if not (a>0 and abs(b)<a):
        raise ValueError("Require a>0 and |b|<a")
    g = block_gram(((a,b),(b,a)))
    result = EqualClassification(a,b,certify_flag(g,_basis(1),(0,2,4)),
                                 certify_flag(g,_basis(-1),(0,2,4)))
    if not result.verify():
        raise AssertionError("Symmetry classification premises failed")
    return result


def main():
    from .discovery import discover_block_flag
    from .saturation import saturate
    assert verify_universal_identities()
    for b in (F(-3,4),F(-3,5),F(0),F(1,2),F(3,5),F(3,4)):
        case = classify_equal(1,b)
        expression,target = case.diagram()
        control = discover_block_flag(case.gram,max_candidates=1000,max_support=2)
        print("b =",b,"comparisons",case.slope_comparisons,
              "ranks",case.canonical_ranks,"chain",target,
              "bounded control",control.stop_reason,control.examined)
        for mode in ("plain","intersection","lattice"):
            result = saturate(expression,mode=mode,structural=True,
                              max_rounds=2,max_nodes=1000)
            assert result.verify() and context_equal(result.expression,target)
            print(" ",mode,"cost",result.cost,"expression",result.expression)


if __name__=="__main__":
    main()
