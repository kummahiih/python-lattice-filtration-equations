"""XXVII: actual singleton tables and explicit simultaneous alternatives."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import KaroubiObject,KaroubiArrow
from .hom_enrichment import dependencies,ZeroArrow,bits
from .residuation import ordinary_plan
from .simultaneous_equations import (
    Unknown,ProductBound,System,compile_pair,top,PRESENT,
)


def exhaustive():
    """Compare projection criterion and two sweep orders with all pairs.

    Use a single actual upstream product table, then typed fixed points
    and independent exhaustive pair order comparisons. None denotes
    formal zero only; ordinary C() is a State.
    """
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    objs = {s:KaroubiObject(f,s) for s in idem}
    homs = {(a,b):(None,)+tuple(m for m in states if table[a,m]==m==table[m,b])
            for a,b in product(idem,repeat=2)}
    deps = {(a,b):dependencies(objs[a],objs[b]) for a,b in homs}
    tops = {k:next(m for m in ms if all(n is None or n.leq(m) for n in ms))
            for k,ms in homs.items()}
    bottoms = {k:next(m for m in ms[1:] if all(m.leq(n) for n in ms[1:]))
               for k,ms in homs.items()}
    def leq(x,y):
        return x is None or (y is not None and x.leq(y))
    def comp(x,y):
        return None if x is None or y is None else table[x,y]
    def residual(k,fixed,bound,unknown_right):
        if fixed is None:
            return tops[k]
        if bound is None:
            return None
        return ordinary_plan(deps[k],fixed,bound,unknown_right=unknown_right).greatest
    def pairle(x,y):
        return leq(x[0],y[0]) and leq(x[1],y[1])
    def maximal(fs):
        return {p for p in fs if not any(p!=q and pairle(p,q) for q in fs)}
    queries = pairs = feasible = greatest = multiple = exact = order_diff = maxima = 0
    ordinary_infeasible = ordinary_greatest = ordinary_maxima = 0
    for a,b,c in product(idem,repeat=3):
        ab,bc = (a,b),(b,c)
        xt,yt = tops[ab],tops[bc]
        xl,yl = bottoms[ab],bottoms[bc]
        candidates = tuple(product(homs[ab],homs[bc]))
        for h in homs[a,c]:
            fs = {p for p in candidates if leq(comp(*p),h)}
            mx = maximal(fs)
            # With formal zero lower bounds each coordinate projects
            # to its top; that pair is a solution iff it is greatest.
            assert ((xt,yt) in fs)==(len(mx)==1)
            first = (xt,residual(bc,xt,h,True))
            second = (residual(ab,yt,h,False),yt)
            assert first in mx and second in mx
            assert (first==second)==(len(mx)==1)
            # Check ordinary-only interval with ordinary least lower bounds.
            fo = {p for p in fs if p[0] is not None and p[1] is not None}
            assert bool(fo)==leq(comp(xl,yl),h)
            if fo:
                xp = residual(ab,yl,h,False)
                yp = residual(bc,xl,h,True)
                assert xp is not None and yp is not None
                assert (xp,yl) in fo and (xl,yp) in fo
                assert all(leq(x,xp) and leq(y,yp) for x,y in fo)
                mo = maximal(fo)
                assert ((xp,yp) in fo)==(len(mo)==1)
                ordinary_greatest += len(mo)==1
                ordinary_maxima += len(mo)
            else:
                ordinary_infeasible += 1
            queries += 1
            pairs += len(candidates)
            feasible += len(fs)
            greatest += len(mx)==1
            multiple += len(mx)>1
            exact += any(comp(*p)==h for p in fs)
            order_diff += first!=second
            maxima += len(mx)
    return (queries,pairs,feasible,greatest,multiple,exact,order_diff,maxima,
            ordinary_infeasible,ordinary_greatest,ordinary_maxima)


def end(frame,term):
    p = KaroubiObject(frame,frame.state(frame.unit))
    return ZeroArrow.lift(KaroubiArrow(p,p,frame.state(term)))


def unary_example():
    f = Frame(("x",))
    a,b = end(f,f.O*f.C("x")),end(f,f.C("x")*f.O)
    i = end(f,f.unit)
    v = Unknown(i.source,i.target)
    sys = System((v,),(ProductBound(a,0,a),ProductBound(0,b,b)))
    result = sys.analyze()
    assert result.greatest==(i,)
    return sys,result,a,b,i


def empty_obstruction():
    f = Frame(())
    i,z = end(f,f.unit),end(f,f.bottom)
    v = Unknown(i.source,i.target,lower=z)
    sys = System((v,v),(ProductBound(0,1,z),))
    result = sys.analyze()
    assert result.feasible and result.greatest is None
    assert result.projections==(i,i)
    first,second = sys.maximize(order=(0,1)),sys.maximize(order=(1,0))
    assert first==(i,z) and second==(z,i)
    return sys,result,first,second


def rectangle_example():
    f = Frame(("a","b"))
    p = KaroubiObject(f,f.state(f.unit))
    z = end(f,f.bottom)
    left,right = end(f,f.O*f.C("a","b")),end(f,f.C("a","b")*f.O)
    target = end(f,f.term(State(frozenset(),frozenset(),
                                frozenset({("a","a"),("b","b")}))))
    sys = System((Unknown(p,p,z,left),Unknown(p,p,z,right)),
                 (ProductBound(0,1,target),))
    result = sys.analyze()
    assert result.projections==(left,right) and result.greatest is None
    plan = compile_pair(left,right,target)
    assert len(plan.conflicts)==2
    return sys,result,plan


def main():
    print("queries, pairs, feasible, greatest, multiple, exact, order changes, "
          "maximal pairs, ordinary infeasible, ordinary greatest, ordinary maxima",exhaustive())
    sys,r,a,b,i = unary_example()
    print("shared unary solution",r.greatest[0].ordinary.term)
    sys,r,x,y = empty_obstruction()
    print("empty frame alternatives",tuple(v.ordinary.term for v in x),
          tuple(v.ordinary.term for v in y))
    sys,r,plan = rectangle_example()
    print("rectangle conflicts",plan.conflicts)
    print("rectangle exact clauses",plan.clauses)


if __name__=="__main__":
    main()
