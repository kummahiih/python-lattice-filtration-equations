"""Executable categorical examples and small independent controls."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import (
    rectangle,idempotent,least_idempotent,KaroubiObject,KaroubiArrow,
    arrow_condition,isomorphic,iso_pair,split_karoubi,boundary_split,
    EdgeCospan,boundary_cospan,boundary_from_cospan,nonpass_cospan,cospan_lift,
    edge_cospans,cospan_product,product_mediator,compact_cup,
)


def exhaustive():
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    for s in states:
        assert idempotent(s)==(s in idem)
        closure = f.state(least_idempotent(f,terms[s]))
        assert closure in idem
        for t in idem:
            assert s.leq(t)==closure.leq(t)
    objects = {s:KaroubiObject(f,s) for s in idem}
    homs = {}
    for a,b in product(idem,repeat=2):
        actual = tuple(m for m in states if table[a,m]==m==table[m,b])
        assert actual==tuple(m for m in states if arrow_condition(a,b,m))
        homs[a,b] = tuple(KaroubiArrow(objects[a],objects[b],m) for m in actual)
    iso = 0
    for a,b in product(idem,repeat=2):
        witnesses = [(m,n) for m,n in product(homs[a,b],homs[b,a])
                     if table[m.state,n.state]==a and table[n.state,m.state]==b]
        assert bool(witnesses)==isomorphic(objects[a],objects[b])
        if witnesses:
            iso += 1
            iso_pair(objects[a],objects[b])
    splits = 0
    for a in idem:
        for m in homs[a,a]:
            if table[m.state,m.state]==m.state:
                split_karoubi(m)
                splits += 1
    return len(states),len(idem),sum(map(len,homs.values())),iso,splits


def boundary_example():
    f = Frame(tuple("ab"))
    a,b = frozenset("a"),frozenset("ab")
    good = f.arrow(f.term(State(a,a,rectangle(b,b))))
    bad = f.arrow(f.term(State(a,a,frozenset({("a","a"),("a","b")}))))
    r,s = boundary_split(good)
    assert r.then(s)==good and s.then(r)==f.boundary_identity(b)
    assert boundary_split(bad) is None
    obj = KaroubiObject(f,f.boundary_identity(a).state)
    k = KaroubiArrow(obj,obj,bad.state)
    u,v = split_karoubi(k)
    assert u.then(v)==k
    assert v.then(u)==u.target.identity
    return f,good,bad,u,v


def cospan_example():
    f,good,bad,u,v = boundary_example()
    assert boundary_from_cospan(boundary_cospan(good))==good
    a,b = nonpass_cospan(u),nonpass_cospan(v)
    assert a.then(b)==nonpass_cospan(u.then(v))
    assert b.then(a)==EdgeCospan.identity(f,a.target)
    assert cospan_lift(a,u.source,u.target)==u
    canonical = cospan_lift(a)
    iso_pair(u.source,canonical.source)
    iso_pair(u.target,canonical.target)
    # The union tensor and self-dual cup/cap give snake identities.
    cup = compact_cup(f,a.target)
    one = EdgeCospan.identity(f,a.target)
    assert cup.tensor(one).then(one.tensor(cup.dagger()))==one
    assert one.tensor(cup).then(cup.dagger().tensor(one))==one
    return a,b


def product_example():
    f = Frame(tuple("ab"))
    universe = rectangle(f.universe,f.universe)
    x = frozenset({("a","a"),("a","b")})
    y = universe-{("a","b")}
    p,q = cospan_product(f,x,y)
    assert p.source==q.source=={("a","a")}
    z = frozenset({("b","a")})
    a = EdgeCospan(f,z,x,x|z)
    b = EdgeCospan(f,z,y,y|z)
    m = product_mediator(a,b)
    assert m.then(p)==a and m.then(q)==b
    assert cospan_product(f,x,x) is None
    return p,q,m


def main():
    print("singleton states, idempotents, Karoubi arrows, isomorphic ordered pairs, splittings",exhaustive())
    f,g,b,u,v = boundary_example()
    print("split in boundary category",g.term)
    print("not split there",b.term,"but Karoubi splitting",u.term,v.term)
    print("cospan equivalence",cospan_example())
    print("covering-pair product",product_example())


if __name__=="__main__":
    main()
