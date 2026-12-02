"""Executable derivations using the typed transformation solver."""
from .transformations import adapted_quotient_example, metric_cancellation_example, Lattice, prefix_quotient
from .symbolic_maps import atom,linear_sum,prove_equal
from .transformation_egraph import solve_maps
from .metric_derivation import expand_pullback


def cancellation_example():
    q=adapted_quotient_example()
    b=atom("b",q.basis_change)
    p=atom("q",q.quotient.map)
    # L -> A -> L -> A -> Q; two inverse basis changes cancel.
    expression=b.inverse().then(b).then(b.inverse().then(p))
    return expression,b.inverse().then(p)


def collective_derivation():
    m=metric_cancellation_example()
    f=linear_sum(*(atom("f"+str(i+1),v) for i,v in enumerate(m.terms)))
    expansion=expand_pullback(f)
    adapted=atom("i",m.inclusion).then(atom("b",m.basis_change))
    return m,f,adapted,expansion


def quotient_composition_example():
    """Successive coordinate quotients and direct quotient, exact metrics."""
    L=Lattice("L",((4,1,1),(1,9,2),(1,2,16)))
    q1=prefix_quotient(L,1,"Q1")
    q2=prefix_quotient(q1.map.target,1,"Q2")
    direct=prefix_quotient(L,2,"Q2")
    f=atom("q1",q1.map).then(atom("q2",q2.map))
    p=atom("p",direct.map)
    return f,p,(q1,q2,direct)


def main():
    expr,target=cancellation_example()
    r=solve_maps(expr)
    print("basis cancellation:",expr,"->",r.expression,"cost",r.original_cost,"->",r.cost)
    assert r.verify() and prove_equal(r.expression,target)
    for w in r.witnesses:
        if w.rule in ("inverse-right","inverse-left","identity-left","identity-right"):
            print(" ",w.rule,":",w.before,"=",w.after)
    m,f,adapted,expansion=collective_derivation()
    print("collective embedding:",f,"=",adapted,prove_equal(f,adapted))
    for t in expansion.diagonal+expansion.cross:
        print(" ",t,"=",t.matrix)
    diag,cross,total=expansion.multiples_of(((2,1),(1,2)))
    print("H coefficients:",diag,cross,total)
    expr=f.dual()
    r=solve_maps(expr)
    assert r.verify()
    print("dual:",expr,"->",r.expression)
    q,p,_=quotient_composition_example()
    print("successive quotients:",q,"=",p,prove_equal(q,p))


if __name__=="__main__":
    main()
