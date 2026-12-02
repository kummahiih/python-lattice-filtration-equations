"""XXIV: exact homs, ideal factorization, naturality and obstructions."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import (
    KaroubiObject,KaroubiArrow,rectangle,idempotent,least_idempotent,
)
from .passing_categories import (
    canonical_nonpass,hom_states,hom_count,nonpassing_factorization,
    reflectable,coreflectable,reflection_unit,coreflection_counit,
    factor_reflection,factor_coreflection,reflect_arrow,coreflect_arrow,
    reverse_state,reverse_object,reverse_arrow,product_idempotent,
)


def exhaustive():
    """Actual singleton-frame product table, independent from hom formulas."""
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    objs = {s:KaroubiObject(f,s) for s in idem}
    homs = {}
    for a,b in product(idem,repeat=2):
        actual = frozenset(m for m in states if table[a,m]==m==table[m,b])
        assert actual==frozenset(hom_states(objs[a],objs[b]))
        assert len(actual)==hom_count(objs[a],objs[b])
        homs[a,b] = actual
        assert product_idempotent(objs[a],objs[b])==(table[a,b] in idem)
    top = State(frozenset(),frozenset(),rectangle(f.universe,f.universe))
    nonpass = tuple(s for s in idem if not s.passes)
    refs = tuple(s for s in idem if reflectable(objs[s]))
    cores = tuple(s for s in idem if coreflectable(objs[s]))
    C = lambda a: State(frozenset(),frozenset(),a.edges)
    eta = lambda a: State(a.sinks,frozenset(),a.edges)
    eps = lambda a: State(frozenset(),a.sources,a.edges)
    R = lambda m: State(frozenset(),frozenset(),m.edges)
    reflection_bijections = coreflection_bijections = 0
    for a in idem:
        assert len(homs[a,top])==(1 if not a.passes else 2**len(f.universe-a.sinks))
        assert len(homs[top,a])==(1 if not a.passes else 2**len(f.universe-a.sources))
        assert (len(homs[a,top])==1)==(a in refs)
        assert (len(homs[top,a])==1)==(a in cores)
        for b in nonpass:
            if a in refs:
                # Universal bijection via actual composition with the unit.
                values = [table[eta(a),m] for m in homs[C(a),b]]
                assert len(values)==len(set(values)) and set(values)==homs[a,b]
                reflection_bijections += 1
            if a in cores:
                values = [table[m,eps(a)] for m in homs[b,C(a)]]
                assert len(values)==len(set(values)) and set(values)==homs[b,a]
                coreflection_bijections += 1
    factorizations = passing = ref_comps = coref_comps = compositions = 0
    for (a,b),ms in homs.items():
        for m in ms:
            assert reverse_state(m) in homs[reverse_state(b),reverse_state(a)]
            if not m.passes:
                middle = C(m)
                u,v = eta(m),eps(m)
                assert u in homs[a,middle] and v in homs[middle,b] and table[u,v]==m
                factorizations += 1
            else:
                assert a.passes and b.passes
                passing += 1
            if a in refs and b in refs:
                assert R(m) in homs[C(a),C(b)]
                assert table[m,eta(b)]==table[eta(a),R(m)]
            if a in cores and b in cores:
                assert R(m) in homs[C(a),C(b)]
                assert table[eps(a),m]==table[R(m),eps(b)]
            for c in idem:
                for n in homs[b,c]:
                    h = table[m,n]
                    assert h in homs[a,c]
                    assert h.passes==(m.passes and n.passes)
                    assert reverse_state(h)==table[reverse_state(n),reverse_state(m)]
                    compositions += 1
                    if a in refs and b in refs and c in refs:
                        assert R(h)==table[R(m),R(n)]
                        ref_comps += 1
                    if a in cores and b in cores and c in cores:
                        assert R(h)==table[R(m),R(n)]
                        coref_comps += 1
    return (len(idem),sum(map(len,homs.values())),passing,factorizations,
            len(refs),len(cores),reflection_bijections,coreflection_bijections,
            compositions,ref_comps,coref_comps)


def obstructions():
    f = Frame(("x",))
    x = f.universe
    z = frozenset()
    C,O = f.C,f.O
    # Idempotents e,f whose actual product is not an idempotent.
    a,b = C("x")*O,O*C("x")
    e,g = (KaroubiObject(f,f.state(t)) for t in (a,b))
    assert not product_idempotent(e,g)
    assert not idempotent(f.state(f.tensor(a,b)))
    # Square closure is not a monoidal nucleus.
    a,b = C("x"),C()
    left = f.tensor(least_idempotent(f,a),least_idempotent(f,b))
    right = least_idempotent(f,f.tensor(a,b))
    assert not f.state(left).leq(f.state(right))
    # Forgetting boundary data cannot extend the edge-apex functor.
    n = KaroubiObject(f,State(z,z,z))
    p = KaroubiObject(f,f.state(f.unit))
    m = KaroubiArrow(n,p,State(z,x,z))
    k = KaroubiArrow(p,n,State(x,z,z))
    h = m.then(k)
    assert h.state.edges==rectangle(x,x)
    assert not m.state.edges and not k.state.edges
    # Even though both arrows lie in the ideal, their composition
    # can add edges at a passing middle object.
    assert not h.state.passes
    top = KaroubiObject(f,State(z,z,rectangle(x,x)))
    assert hom_count(p,top)==hom_count(top,p)==2
    assert hom_count(n,top)==hom_count(top,n)==1
    return f,e,g,left,right,m,k,h


def adjunction_example():
    f = Frame(tuple("ab"))
    V,z = f.universe,frozenset()
    E = rectangle(frozenset("a"),V)
    a = KaroubiObject(f,State(V,frozenset("a"),E,True))
    b = KaroubiObject(f,State(z,z,E|{("b","b")}))
    eta = reflection_unit(a)
    m = KaroubiArrow(a,b,State(V,z,b.state.edges))
    h = factor_reflection(m)
    assert eta.then(h)==m
    dual = reverse_arrow(m)
    k = factor_coreflection(dual)
    assert k.then(coreflection_counit(dual.target))==dual
    assert reverse_arrow(h)==k
    assert reverse_arrow(reverse_arrow(m))==m
    assert reflect_arrow(m)==h
    assert coreflect_arrow(dual)==k
    u,v = nonpassing_factorization(m)
    assert u.then(v)==m
    return m,h,dual,k


def main():
    print("idempotents, arrows, passing, ideal, reflectable, coreflectable, "
          "reflection bijections, coreflection bijections, compositions, "
          "reflection composites, coreflection composites",exhaustive())
    f,e,g,l,r,m,k,h = obstructions()
    print("non-idempotent product",f.tensor(f.term(e.state),f.term(g.state)))
    print("nucleus obstruction",f.state(l),f.state(r))
    print("new mixed-composite edge",h.state.edges)
    a,b,c,d = adjunction_example()
    print("reflection and coreflection factors",a.term,b.term,c.term,d.term)


if __name__=="__main__":
    main()
