"""Actual upstream controls for XXVIII, with explicit finite budgets."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import KaroubiObject,KaroubiArrow
from .hom_enrichment import ZeroArrow,dependencies
from .simultaneous_equations import Unknown,top,generator_keys
from .exact_equations import Equation,ExactSystem,square_interval


def exhaustive():
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    queries = pairs = feasible = exact = with_roots = multiple_roots = multiple_max = 0
    for e in idem:
        obj = KaroubiObject(f,e)
        zero = ZeroArrow(obj,obj)
        hom = (zero,)+tuple(ZeroArrow.lift(KaroubiArrow(obj,obj,s))
                            for s in states if table[e,s]==s==table[s,e])
        def square(x):
            if x.ordinary is None:
                return zero
            s = x.ordinary.state
            return ZeroArrow.lift(KaroubiArrow(obj,obj,table[s,s]))
        squares = {x:square(x) for x in hom}
        var = Unknown(obj,obj)
        for h in hom:
            fs = { (x,) for x in hom if squares[x].leq(h)}
            roots = { (x,) for x in hom if squares[x]==h}
            interval = square_interval(h)
            if interval is None:
                assert not roots
            else:
                lo,hi = interval
                assert roots=={(x,) for x in hom if lo.leq(x) and x.leq(hi)}
            upper = ExactSystem((var,),(Equation(0,0,h,False),)).compile()
            eq = ExactSystem((var,),(Equation(0,0,h),)).compile()
            a,b = upper.search(budget=128),eq.search(budget=128)
            assert a.complete and b.complete
            assert set(a.solutions)==fs and set(b.solutions)==roots
            mx = {x for x in fs if not any(x!=y and x[0].leq(y[0]) for y in fs)}
            assert set(a.extrema())==mx
            assert upper.maximize_upper() in mx
            # Every maximal solution can be reached by requiring its bits.
            for (x,) in mx:
                yes = {(0,k) for k in generator_keys(x)}
                assert upper.maximize_upper(positive=yes)==(x,)
            queries += 1
            pairs += len(hom)
            feasible += len(fs)
            exact += len(roots)
            with_roots += bool(roots)
            multiple_roots += len(roots)>1
            multiple_max += len(mx)>1
    return queries,pairs,feasible,exact,with_roots,multiple_roots,multiple_max


def arrow(p,s):
    return ZeroArrow.lift(KaroubiArrow(p,p,s))


def shared_cover():
    """Exact equations x*y=h and y*z=h, with two incomparable minima."""
    f = Frame(("x",))
    p = KaroubiObject(f,f.state(f.unit))
    empty = frozenset()
    lo = arrow(p,State(empty,empty,empty))
    h = arrow(p,State(empty,empty,frozenset({("x","x")})))
    v = Unknown(p,p,lo,h)
    sys = ExactSystem((v,v,v),(Equation(0,1,h),Equation(1,2,h)))
    formula = sys.compile()
    result = formula.search(budget=64)
    assert result.complete and len(result.solutions)==5
    assert set(result.extrema(minimal=True))=={(lo,h,lo),(h,lo,h)}
    assert result.extrema()==((h,h,h),)
    return formula,result,lo,h


def square_obstruction():
    f = Frame(("x",))
    p = KaroubiObject(f,f.state(f.unit))
    empty = frozenset()
    h = arrow(p,State(f.universe,f.universe,empty))
    lo = arrow(p,State(empty,empty,empty))
    v = Unknown(p,p,lo,h)
    formula = ExactSystem((v,),(Equation(0,0,h,False),)).compile()
    result = formula.search(budget=64)
    assert result.complete and len(result.solutions)==3
    assert len(result.extrema())==2 and square_interval(h) is None
    yes = {(0,("left","x")),(0,("right","x"))}
    assert formula.propagate(yes)[3] is not None
    return formula,result,h


def two_label_roots():
    f = Frame(("a","b"))
    p = KaroubiObject(f,f.state(f.unit))
    h = arrow(p,State(f.universe,f.universe,
                      frozenset(product(f.labels,repeat=2))))
    lo,hi = square_interval(h)
    v = Unknown(p,p,lo,hi)
    result = ExactSystem((v,),(Equation(0,0,h),)).compile().search(budget=128)
    assert result.complete and len(result.solutions)==16
    assert result.extrema(minimal=True)==((lo,),)
    assert result.extrema()==((hi,),)
    return lo,hi,result


def main():
    print("square queries, candidates, feasible, exact, with roots, multiple roots, "
          "multiple maxima",exhaustive())
    f,r,lo,h = shared_cover()
    print("shared exact solutions",len(r.solutions),"minimal",len(r.extrema(minimal=True)))
    f,r,h = square_obstruction()
    print("square conflicts",f.conflicts,"maxima",len(r.extrema()))
    lo,hi,r = two_label_roots()
    print("two-label square roots",len(r.solutions),"least",lo.ordinary.term,
          "greatest",hi.ordinary.term)


if __name__=="__main__":
    main()
