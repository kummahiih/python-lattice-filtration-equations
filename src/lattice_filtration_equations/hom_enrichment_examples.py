"""Executable XXV controls; compare with actual upstream operations."""
from itertools import product

from .categorical_foundations import Frame,State,finite_states
from .categorical_completion import KaroubiObject,KaroubiArrow
from .hom_enrichment import dependencies,join,meet,ZeroArrow,ReesArrow


def exhaustive():
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    pairs = tuple(product(states,repeat=2))
    mul = {(a,b):f.state(f.tensor(terms[a],terms[b])) for a,b in pairs}
    plus = {(a,b):f.state(f.join(terms[a],terms[b])) for a,b in pairs}
    cap = {(a,b):f.state(f.meet(terms[a],terms[b])) for a,b in pairs}
    idem = tuple(s for s in states if mul[s,s]==s)
    objs = {s:KaroubiObject(f,s) for s in idem}
    homs = {}
    lattice_pairs = distributions = meet_failures = 0
    for a,b in product(idem,repeat=2):
        actual = {m for m in states if mul[a,m]==m==mul[m,b]}
        d = dependencies(objs[a],objs[b])
        ideals = tuple(d.ideals())
        assert len(ideals)==len(actual)
        assert {d.decode_state(i) for i in ideals}==actual
        for i in ideals:
            assert d.ideal(d.arrow(i))==i
        for x in d.optional:
            assert d.principal(x) in ideals
        homs[a,b] = actual
        for m,n in product(actual,repeat=2):
            assert plus[m,n] in actual and cap[m,n] in actual
            assert plus[m,n].sinks==m.sinks|n.sinks
            assert plus[m,n].sources==m.sources|n.sources
            assert plus[m,n].edges==m.edges|n.edges
            assert plus[m,n].passes==(m.passes or n.passes)
            assert cap[m,n].sinks==m.sinks&n.sinks
            assert cap[m,n].sources==m.sources&n.sources
            assert cap[m,n].edges==m.edges&n.edges
            assert cap[m,n].passes==(m.passes and n.passes)
            lattice_pairs += 1
    for a,b,c in product(idem,repeat=3):
        left,right = homs[a,b],homs[b,c]
        for x,y,z in product(left,left,right):
            assert mul[plus[x,y],z]==plus[mul[x,z],mul[y,z]]
            meet_failures += mul[cap[x,y],z]!=cap[mul[x,z],mul[y,z]]
            distributions += 1
        for x,y,z in product(left,right,right):
            assert mul[x,plus[y,z]]==plus[mul[x,y],mul[x,z]]
            meet_failures += mul[x,cap[y,z]]!=cap[mul[x,y],mul[x,z]]
            distributions += 1
    return len(homs),sum(map(len,homs.values())),lattice_pairs,distributions,meet_failures


def witnesses():
    f = Frame(("x",))
    p = KaroubiObject(f,f.state(f.unit))
    def end(t):
        return KaroubiArrow(p,p,f.state(t))
    a,b = p.identity,end(f.C("x")*f.O)
    bottom = end(f.C())
    assert meet(a,b)==bottom
    assert a.then(b)==b==b.then(b)
    assert meet(a.then(b),b.then(b))==b
    assert bottom.then(b)==bottom!=b
    assert b.then(bottom)==b!=bottom
    # Dual witness for the other variable.
    c = end(f.O*f.C("x"))
    assert meet(a,c)==bottom
    assert c.then(a)==c==c.then(c)
    assert c.then(meet(a,c))==bottom!=c
    zero = ZeroArrow(p,p)
    x,y = ZeroArrow.lift(b),ZeroArrow.lift(bottom)
    assert zero!=y and zero.leq(y) and not y.leq(zero)
    assert x.then(zero)==zero==zero.then(x)
    assert zero.join(x)==x and x.join(zero)==x
    assert ZeroArrow.identity(p).then(x)==x==x.then(ZeroArrow.identity(p))
    # Rees quotient destroys nonpassing information, including bottom
    # and b, while retaining distinct passing arrows.
    assert ReesArrow.quotient(b)==ReesArrow.quotient(bottom)
    assert ReesArrow.quotient(join(a,b))!=ReesArrow.quotient(a)
    return a,b,bottom,c


def main():
    print("homs, arrows, lattice pairs, binary distributions, meet failures",exhaustive())
    a,b,z,c = witnesses()
    print("meet obstruction",a.term,b.term,z.term)
    print("dual obstruction",a.term,c.term,z.term)


if __name__=="__main__":
    main()
