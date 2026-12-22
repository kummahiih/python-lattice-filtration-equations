"""XXX: finite, exact score-cut model of the canonical-filtration proof.

Masks represent coordinate subsets, not all sublattices of a metric lattice.
Integer/rational degrees are supplied; nonmodular supermodular examples
are abstract controls, not asserted realizable lattice metrics.
"""
from fractions import Fraction
from ._rational import native_fraction
from itertools import product
from functools import reduce
from operator import mul, add

from category_equations import from_operator
from .semantics import context_equal


class ScoreModel:
    def __init__(self, degrees):
        self.degrees = tuple(native_fraction(d) for d in degrees)
        n = len(self.degrees)
        if not n or n & (n-1) or self.degrees[0] != 0:
            raise ValueError("Expected a complete normalized powerset degree table")
        self.objects = tuple(range(n))
        self.top = n-1
        if any(self.degrees[a]+self.degrees[b] >
               self.degrees[a & b]+self.degrees[a | b]
               for a,b in product(self.objects, repeat=2)):
            raise ValueError("Degree is not supermodular")
        self.I, self.O, self.C = from_operator(lambda a,b: None)

    def score(self, a, t):
        return self.degrees[a]-Fraction(t)*a.bit_count()

    def optimizers(self, t):
        h = max(self.score(a,t) for a in self.objects)
        return tuple(a for a in self.objects if self.score(a,t)==h)

    def cut(self, t):
        h = tuple(a for a in self.objects if all(
            self.score(w,t)<=self.score(a,t) for w in self.objects if w & a == w))
        l = tuple(a for a in self.objects if all(
            self.score(w,t)<self.score(a,t) for w in self.objects
            if a & w == a and w!=a))
        return h,l

    def stage(self,t):
        return reduce(lambda a,b:a|b,self.optimizers(t),0)

    def frozen(self, term):
        return self.O*term*self.O

    def rectangle(self, a, b):
        return self.frozen(self.C(*a)*self.C(*b))

    def relation(self):
        return reduce(add,(self.rectangle((a,),(b,)) for a,b in
                           product(self.objects,repeat=2) if a & b == a),self.C())

    def residual(self, high):
        """Greatest set of labels X with frozen C(high)*C(X) <= E.
        Compute by single-column category equations, not slope evaluation.
        This is the rectangle special case of a right residual.
        """
        e = self.relation()
        return tuple(b for b in self.objects if
                     context_equal(self.rectangle(high,(b,))-e,self.C()))

    def certificate(self,t):
        h,l=self.cut(t)
        f=self.stage(t)
        e=self.relation()
        right=self.residual(h)
        # Universal high-to-low rectangle and independently computed cap.
        return (context_equal(self.rectangle(h,l)-e,self.C())
                and set(l)<=set(right) and f in h and f in l
                and reduce(lambda a,b:a|b,h,0)==f
                and reduce(lambda a,b:a&b,l,self.top)==f
                and all(f & a==a for a in self.optimizers(t))
                and right==tuple(b for b in self.objects if f & b == f))

    def thresholds(self):
        # All pairwise score crossings with distinct ranks; sample each gap
        # and both unbounded tails, using exact fractions.
        walls=sorted({(self.degrees[a]-self.degrees[b])/
                      (a.bit_count()-b.bit_count()) for a,b in
                      product(self.objects,repeat=2) if a.bit_count()!=b.bit_count()})
        if not walls:
            return (Fraction(0),)
        return tuple(sorted(set(walls+[walls[0]-1,walls[-1]+1]+
                                [(a+b)/2 for a,b in zip(walls,walls[1:])]),
                            reverse=True))

    def chain(self):
        return tuple(dict.fromkeys(self.stage(t) for t in self.thresholds()))

    def chain_terms(self):
        stages=self.chain()
        expanded=reduce(add,(self.rectangle((a,),(b,)) for i,a in
                             enumerate(stages) for b in stages[i+1:]),self.C())
        if len(stages)==1:
            return expanded,self.C()
        compact=reduce(mul,[self.C(stages[0])]+
                       [self.C(a)+self.I for a in stages[1:-1]]+
                       [self.C(stages[-1])])
        return expanded,self.frozen(compact)

    def verify(self):
        ts=self.thresholds()
        chain=self.chain()
        if not all(self.certificate(t) for t in ts):
            return False
        if chain[0]!=0 or chain[-1]!=self.top or any(
                a & b!=a or a==b for a,b in zip(chain,chain[1:])):
            return False
        # Successive quotient slopes, and semistability of each interval
        # in the finite order model.
        slopes=tuple((self.degrees[b]-self.degrees[a])/
                     (b.bit_count()-a.bit_count()) for a,b in zip(chain,chain[1:]))
        return (all(a>b for a,b in zip(slopes,slopes[1:]))
                and all((self.degrees[w]-self.degrees[a]) <=
                        s*(w.bit_count()-a.bit_count())
                        for a,b,s in zip(chain,chain[1:],slopes)
                        for w in self.objects if a & w==a and w & b==w)
                and context_equal(*self.chain_terms()))


def orthogonal_model(exponents):
    """Build from an iterable of base-2 degrees; squared lengths are 2**(-2*d)."""
    exponents = tuple(exponents)
    return ScoreModel(tuple(
        sum(d for i, d in enumerate(exponents) if a & (1 << i))
        for a in range(1 << len(exponents))
    ))


def exhaustive():
    count=0
    for a,b,c in product(range(-2,3),repeat=3):
        if a+b>c:
            continue
        model=ScoreModel((0,a,b,c))
        assert model.verify()
        count+=1
    return count


def main():
    m=orthogonal_model((3,1,1,-1))
    print("orthogonal chain:",m.chain())
    print("certified:",m.verify())
    m=ScoreModel((0,3,1,6))
    print("nonmodular abstract chain:",m.chain())
    print("high, low, residual at 3:",*m.cut(3),m.residual(m.cut(3)[0]))
    print("exhaustive supermodular tables:",exhaustive())


if __name__=="__main__":
    main()
