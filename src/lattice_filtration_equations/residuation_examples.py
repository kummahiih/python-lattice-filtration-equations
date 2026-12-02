"""XXVI actual-term tables, factor derivations and principal products."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import KaroubiObject,KaroubiArrow
from .hom_enrichment import bits,dependencies,ZeroArrow,PASS
from .residuation import ordinary_plan,right_factor,left_factor,principal_composition


def exhaustive():
    """Independent actual upstream multiplication, including formal zeros."""
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    objs = {s:KaroubiObject(f,s) for s in idem}
    homs = {(a,b):tuple(m for m in states if table[a,m]==m==table[m,b])
            for a,b in product(idem,repeat=2)}
    deps = {(a,b):dependencies(objs[a],objs[b]) for a,b in homs}
    tops = {(a,b):next(m for m in ms if all(n.leq(m) for n in ms))
            for (a,b),ms in homs.items()}
    def leq(x,y):
        return x is None or (y is not None and x.leq(y))
    queries = checks = ordinary = formal = exact = nonexact = constant_fail = 0
    for a,b,c in product(idem,repeat=3):
        for unknown_right in (True,False):
            fixed_type,unknown_type = ((a,b),(b,c)) if unknown_right else ((b,c),(a,b))
            d = deps[unknown_type]
            for fixed,bound in product((None,)+homs[fixed_type],(None,)+homs[a,c]):
                if fixed is None:
                    greatest = tops[unknown_type]
                    plan = None
                elif bound is None:
                    greatest = None
                    plan = None
                else:
                    plan = ordinary_plan(d,fixed,bound,unknown_right=unknown_right)
                    greatest = plan.greatest
                    constant_fail += bool(plan.constant_missing)
                def compose(x):
                    if x is None or fixed is None:
                        return None
                    return table[fixed,x] if unknown_right else table[x,fixed]
                candidates = (None,)+homs[unknown_type]
                # Check both directions of the adjunction against every
                # candidate, rather than accepting a maximal-looking result.
                assert greatest in candidates
                output = compose(greatest)
                assert leq(output,bound)
                for x in candidates:
                    assert leq(compose(x),bound)==leq(x,greatest)
                    if plan is not None and x is not None:
                        if leq(x,greatest):
                            cover = (plan.clauses is not None and
                                     all(ks & (bits(x)-d.forced) for _,ks in plan.clauses))
                            assert cover==(compose(x)==bound)
                    checks += 1
                if plan is not None:
                    assert (plan.clauses is not None)==(output==bound)
                queries += 1
                ordinary += greatest is not None
                formal += greatest is None
                exact += output==bound
                nonexact += output!=bound
    return queries,checks,ordinary,formal,exact,nonexact,constant_fail


def cover_example():
    """Two independent disjunctive output obligations, four minimal factors."""
    f = Frame(("a","b"))
    p = KaroubiObject(f,f.state(f.unit))
    def end(t):
        return KaroubiArrow(p,p,f.state(t))
    fixed = ZeroArrow.lift(end(f.O*f.C("a")))
    target = ZeroArrow.lift(end(f.term(State(frozenset(),frozenset("a"),
                                           frozenset({("a","b")})))))
    result = right_factor(fixed,target)
    assert result.exact
    first = ZeroArrow.lift(end(f.C("b")*f.O+f.O*f.C("a")))
    second = ZeroArrow.lift(end(f.term(State(frozenset(),frozenset(),
                                            frozenset({("a","b")}),True))))
    assert fixed.then(first)==target==fixed.then(second)
    return fixed,target,result,first,second


def obstructions():
    f = Frame(("x",))
    p = KaroubiObject(f,f.state(f.unit))
    def end(t):
        return ZeroArrow.lift(KaroubiArrow(p,p,f.state(t)))
    a,z,i = end(f.C("x")*f.O),end(f.C()),end(f.unit)
    impossible = right_factor(a,z)
    assert impossible.factor.ordinary is None
    assert impossible.plan.constant_missing=={("left","x")}
    strict = right_factor(z,i)
    assert strict.factor.ordinary is not None and not strict.exact
    assert strict.composite==z
    # Cross edge requires BOTH generators; neither base/feature
    # product contains it. These are actual upstream terms.
    m,n = end(f.O*f.C("x")),a
    out,pieces = principal_composition(m.ordinary,n.ordinary)
    assert out.state.edges=={("x","x")}
    assert sum(bool(piece.state.edges) for piece in pieces)==1
    return impossible,strict,out,pieces


def main():
    print("queries, adjunction checks, ordinary, formal zero, exact, strict, "
          "ordinary constant failures",exhaustive())
    fixed,target,result,first,second = cover_example()
    print("fixed",fixed.ordinary.term,"target",target.ordinary.term)
    print("greatest",result.factor.ordinary.term,"two factors",
          first.ordinary.term,second.ordinary.term)
    print("exact cover clauses",result.plan.clauses)
    a,b,c,pieces = obstructions()
    print("constant obstruction",a.plan.constant_missing)
    print("strict residual composite",b.composite.ordinary.term)
    print("principal composition",c.term,len(pieces))


if __name__=="__main__":
    main()
