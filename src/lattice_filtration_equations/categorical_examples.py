"""XXII: categorical laws, obstructions, and a geometric functor."""
from itertools import product
from category_equations import Category

from .categorical_foundations import (
    Frame,State,finite_states,associativity_obstruction,check_completion_arrow,
)
from .graph_completion import _edges
from .semantics import context_equal
from .masked_examples import split
from .masked_deduction import observe, solve_masked


def exhaustive():
    """Check all singleton-frame contextual states and their universal laws."""
    f = Frame(("x",))
    states = tuple(finite_states(f))
    terms = {s:f.term(s) for s in states}
    table,joins,meets = {},{},{}
    for a,b in product(states,repeat=2):
        table[a,b] = f.state(f.tensor(terms[a],terms[b]))
        joins[a,b] = f.state(f.join(terms[a],terms[b]))
        meets[a,b] = f.state(f.meet(terms[a],terms[b]))
        assert (a.leq(b) and b.leq(a))==(a==b)
    unit = f.state(f.unit)
    for a in states:
        assert table[a,unit]==table[unit,a]==a
        assert context_equal(f.tensor(terms[a],f.unit),terms[a])
    triples = monotone = 0
    for a,b,c in product(states,repeat=3):
        assert table[table[a,b],c]==table[a,table[b,c]]
        assert joins[a,b].leq(c)==(a.leq(c) and b.leq(c))
        assert c.leq(meets[a,b])==(c.leq(a) and c.leq(b))
        assert table[a,joins[b,c]]==joins[table[a,b],table[a,c]]
        assert table[joins[a,b],c]==joins[table[a,c],table[b,c]]
        if a.leq(b):
            assert table[a,c].leq(table[b,c])
            assert table[c,a].leq(table[c,b])
            monotone += 1
        triples += 1
    return len(states),len(table),triples,monotone


def typed_example():
    f = Frame(tuple("abcd"))
    a,b,c,d = (f.boundary_identity((x,)) for x in f.labels)
    # Construct actual saturated terms with optional internal edges.
    C = f.C
    ab = f.arrow(a.term*C("a")*C("b")*b.term)
    bc = f.arrow(b.term*C("b")*C("c")*c.term)
    cd = f.arrow(c.term*C("c")*C("d")*d.term)
    assert a.then(ab)==ab==ab.then(b)
    assert ab.then(bc).then(cd)==ab.then(bc.then(cd))
    return f,ab,bc,cd


def geometric_example():
    f = Frame(tuple("abc"))
    term = f.C("a")*f.C("b","c")
    p = f.relabel(term,tuple("bca"))
    q = f.relabel(f.term(p.target),tuple("acb"))
    composite = p.then(q)
    assert composite.lattice_map()==p.lattice_map().then(q.lattice_map())
    assert p.then(p.inverse()).images==f.labels
    assert p.then(p.inverse()).lattice_map()==p.lattice_map().identity(p.lattice_map().source)
    return p,q,composite


def nonmonotone_gram():
    f = Frame(tuple("ab"))
    old = f.term(State(f.universe,f.universe,frozenset({("a","a")})))
    new = f.term(State(f.universe,f.universe,frozenset({("a","a"),("b","a")})))
    inclusion = f.inclusion(old,new)
    g,h = (f.lattice(s).gram for s in (inclusion.source,inclusion.target))
    diff = tuple(tuple(y-x for x,y in zip(a,b)) for a,b in zip(g,h))
    v = (1,-1)
    value = sum(v[i]*diff[i][j]*v[j] for i,j in product(range(2),repeat=2))
    assert value==-1
    return inclusion,diff,value


def completion_example():
    ex = split(1)
    o = ex.observation
    labels = o.rows+o.columns+tuple(v for v in o.term.sinks|o.term.sources
                                    if not isinstance(v,Category))
    labels += tuple(v for e in _edges(o.term) for v in e)
    f = Frame(tuple(dict.fromkeys(labels)),o.term.operator)
    # The original XIX fixture deliberately has an asymmetric I sink.
    # Preserve it as a negative control; add its missing exposed I
    # source without changing any frozen edge or Gram observation.
    balanced = o.term+f.O*f.C(f.I)
    assert _edges(balanced)==_edges(o.term)
    assert f.state(balanced).passes
    obs = observe(balanced,o.rows,o.columns,o.known)
    p = solve_masked(obs,ex.gram)
    return check_completion_arrow(f,p)


def main():
    print("singleton states, products, triples, monotone triples",exhaustive())
    f = Frame(tuple("xy"))
    left,right = associativity_obstruction(f,"x","y")
    print("unbalanced counterexample",left,right,_edges(left),_edges(right))
    f,a,b,c = typed_example()
    print("typed composite",a.then(b).then(c).term,a.then(b).then(c).state)
    p,q,r = geometric_example()
    print("relabeling functor",p.lattice_map().matrix,q.lattice_map().matrix,r.lattice_map().matrix)
    print("Loewner counterexample",nonmonotone_gram()[1:])
    arrow = completion_example()
    print("completion refinement",arrow.target.edges-arrow.source.edges)


if __name__=="__main__":
    main()
