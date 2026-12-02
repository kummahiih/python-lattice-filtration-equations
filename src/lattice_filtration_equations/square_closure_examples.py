"""Actual category-equation controls for XXIX."""
from itertools import product
from .categorical_foundations import Frame,finite_states
from .categorical_completion import KaroubiObject,KaroubiArrow
from .hom_enrichment import ZeroArrow
from .square_closure import (square,cross_join_defect,nucleus_defect,
    admissible,exclusion_witness,quotient_join,quotient_product)


def examples():
    f = Frame(("x",))
    p = KaroubiObject(f,f.state(f.unit))
    def lift(t):
        return ZeroArrow.lift(KaroubiArrow(p,p,f.state(t)))
    C,I,O = f.C,f.I,f.O
    x,z = lift(C("x")),lift(C())
    a,b = lift(C("x")*O),lift(O*C("x"))
    edge = frozenset({("x","x")})
    assert square(a)==a and square(b)==b
    assert cross_join_defect(a,b)==edge
    assert square(a.join(b))==square(x)
    assert a.join(b)==x
    # Same root class, different composites with an excluded context.
    assert square(x.then(z))!=square(square(x).then(z))
    assert nucleus_defect(x,z)==edge
    y,w = exclusion_witness(z)
    assert w==("x","x") and y.ordinary.state.passes
    assert f.lattice(a.ordinary.state).gram==f.lattice(b.ordinary.state).gram
    assert f.lattice(x.ordinary.state).det_squared==1
    assert f.lattice(square(x).ordinary.state).det_squared==2
    assert admissible(x) and not admissible(z)
    # The formal zero is safe but cannot be identified with C().
    zero = ZeroArrow(p,p)
    assert zero!=z and admissible(zero) and square(zero)==zero
    return a,b,x,z,y


def exhaustive():
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table = {(s,t):f.state(f.tensor(terms[s],terms[t]))
             for s,t in product(states,repeat=2)}
    idem = tuple(s for s in states if table[s,s]==s)
    counts = [0]*8
    for e in idem:
        p = KaroubiObject(f,e)
        zero = ZeroArrow(p,p)
        hom = (zero,)+tuple(ZeroArrow.lift(KaroubiArrow(p,p,s))
                           for s in states if table[e,s]==s==table[s,e])
        closed = {x:square(x) for x in hom}
        D = {x for x in hom if admissible(x)}
        counts[0] += len(hom)
        counts[1] += len(D)
        counts[2] += len(hom)-len(D)
        assert zero in D and ZeroArrow.identity(p) in D
        for a in hom:
            assert admissible(a)==admissible(closed[a])
            if a not in D:
                y,edge = exclusion_witness(a)
                assert y in D and edge in nucleus_defect(a,y)
                assert not closed[a].then(closed[y]).leq(closed[a.then(y)])
            for b in hom:
                ab = a.then(b)
                ja,jb = closed[a],closed[b]
                actual = ja.then(jb)
                target = closed[ab]
                missing = nucleus_defect(a,b)
                assert bool(missing)==(not actual.leq(target))
                assert (square(actual)==target)==(not missing)
                if actual.ordinary is not None:
                    assert missing==actual.ordinary.state.edges-target.ordinary.state.edges
                raw = ja.join(jb)
                jjoin = closed[a.join(b)]
                defect = cross_join_defect(a,b)
                assert bool(defect)==(raw!=jjoin)
                if raw.ordinary is not None:
                    assert defect==jjoin.ordinary.state.edges-raw.ordinary.state.edges
                assert square(raw)==jjoin
                counts[3] += 1
                counts[4] += bool(missing)
                counts[5] += bool(defect)
                counts[6] += actual!=target
                if a in D and b in D:
                    counts[7] += 1
                    assert ab in D and a.join(b) in D and not missing
                    assert quotient_product(ja,jb)==target
                    assert quotient_join(ja,jb)==jjoin
    return tuple(counts)


def main():
    a,b,x,z,y = examples()
    print("original left and right terms",a.ordinary.term,b.ordinary.term)
    print("join",x.ordinary.term,"square",square(x).ordinary.term)
    print("nucleus obstruction",nucleus_defect(x,z),"passing witness",y.ordinary.term)
    print("arrows, domain, excluded, pairs, nucleus failures, join failures, "
          "raw product failures, domain pairs",exhaustive())


if __name__=="__main__":
    main()
