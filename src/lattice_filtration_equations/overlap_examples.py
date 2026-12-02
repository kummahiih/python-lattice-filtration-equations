"""XX: matched controls for off-diagonal category deductions."""
from dataclasses import dataclass
from itertools import product

from .deduction_examples import _start
from .masked_deduction import observe, solve_masked, full_gram_control
from .overlap_deduction import solve_overlap
from .graph_completion import _edges
from .semantics import context_equal
from .compositional_deduction import expression_cost


@dataclass(frozen=True)
class Example:
    name: str
    observation: object
    gram: tuple
    count: int
    expected: tuple
    max_patterns: int = 256
    max_assignments: int = 4096


def disjoint():
    rows,cols = tuple("ab"),tuple("xyzw")
    obs = observe(_start((("a","xy"),),boundary=True),rows,cols,
                  {("a",v) for v in cols})
    return Example("disjoint",obs,((3,0),(0,3)),1,("stalled","verified","verified"))


def maximal():
    rows,cols = tuple("ab"),tuple("xyzw")
    obs = observe(_start((("a","xy"),("b","z")),boundary=True),rows,cols,
                  {("a",v) for v in cols}|{("b","z")})
    return Example("maximal",obs,((3,2),(2,4)),1,("stalled","verified","verified"))


def collective():
    # Five independently specified signatures for a+b=d+e+2f.
    # Retaining b*e=0 at y allows the collective kernel to deduce e(y)=0,
    # even though neither partner was known there. The graph still
    # has four full-Gram realizations: this is a strict PREFIX gain.
    rows,cols = tuple("abdef"),tuple("xyzwt")
    truth = ((0,1,1,0,0),(0,0,0,0,0),(1,0,0,1,0),
             (1,1,0,0,1),(1,0,1,0,0))
    mask = ((None,None,1,0,0),(0,None,None,None,0),
            (None,None,None,None,0),(None,None,0,0,None),
            (1,None,None,None,0))
    g = tuple(tuple(sum(x[i]*x[j] for x in truth)+int(i==j)
                    for j in range(len(rows))) for i in range(len(rows)))
    known = {(u,v) for j,v in enumerate(cols) for i,u in enumerate(rows)
             if mask[j][i] is not None}
    observed = [(u,v) for j,v in enumerate(cols) for i,u in enumerate(rows)
                if mask[j][i]==1]
    obs = observe(_start(observed,boundary=True),rows,cols,known)
    return Example("collective",obs,g,4,("stalled","stalled","stalled"),
                   max_assignments=32768)


def batch():
    rows,cols = tuple("ab"),tuple("xyzw")
    obs = observe(_start((("a","xy"),),boundary=True),rows,cols,
                  {("a",v) for v in cols})
    intermediate = Example("intermediate",obs,((3,1),(1,2)),2,
                           ("stalled","stalled","stalled"))
    bad = observe(_start((("a","xy"),("b","x")),boundary=True),rows,cols,
                  {("a",v) for v in cols}|{("b","x")})
    inconsistent = Example("overlap-conflict",bad,((3,0),(0,3)),0,
                           ("stalled","infeasible","infeasible"))
    # Product-one facts force both bits, not just one known partner.
    two = observe(_start((),boundary=True),rows,tuple("xy"),())
    # With equal complete rows, kernel alone leaves both columns
    # ambiguous and the row counts themselves already force all ones.
    # Disable neither diagonal nor kernel here; this is a control.
    both = Example("both-full",two,((3,2),(2,3)),1,
                   ("verified","verified","verified"))
    c = collective()
    limited = Example("width-limited",c.observation,c.gram,c.count,
                      ("stalled","stalled","stalled"),1,c.max_assignments)
    return (disjoint(),maximal(),intermediate,inconsistent,both,c,limited)


def check(ex):
    modes = ("off","bits","relational")
    obs = ex.observation
    programs = tuple(solve_overlap(obs,ex.gram,overlap_mode=m,max_patterns=ex.max_patterns)
                     for m in modes)
    old = solve_masked(obs,ex.gram,max_patterns=ex.max_patterns)
    oracle = full_gram_control(obs,ex.gram,max_assignments=ex.max_assignments)
    assert oracle.count==ex.count
    assert old.status==programs[0].status
    assert old.known_after==programs[0].known_after
    assert old.pattern_tests==programs[0].pattern_tests
    assert old.diagonal_tests==programs[0].diagonal_tests
    assert old.formula_cells==programs[0].formula_cells
    assert tuple(p.status for p in programs)==ex.expected
    for p in programs:
        assert p.verify()
        if p.status=="verified":
            assert oracle.status=="unique"
            assert frozenset(e for e in _edges(p.result) if e in obs.frame)==oracle.positives
            assert p.pair_certificate(0,1).is_isometric_embedding
            if p.discovery.basis:
                assert p.metric_certificate().is_isometric_embedding
        else:
            assert p.result is None
            if p.status in ("infeasible","inconsistent_gram"):
                assert oracle.count==0
    if old.result is not None:
        assert context_equal(old.result,programs[0].result)
    return programs,oracle


def main():
    for ex in batch():
        programs,oracle = check(ex)
        print(ex.name,"full assignments",oracle.tests,"solutions",oracle.count)
        for p in programs:
            print("  ",p.overlap_mode,p.status,"known",len(p.known_after),
                  "products",len(p.products_after),"patterns",p.pattern_tests,
                  "diagonals",p.diagonal_tests,"pair scans",p.pair_tests,
                  "cells",p.formula_cells,"cost",expression_cost(p.result) if p.result is not None else None)
            for s in p.steps:
                print("    ",s.inference,s.labels)
                if s.inference.kind=="kernel":
                    rel = p.selected[s.inference.index]
                    print("      relation",rel.coefficients,"weights",rel.weights,"divisor",rel.divisor)
                for u,star in s.stars:
                    print("      ",u,":",star)
                print("      raw",s.raw,"repaired",s.result)
            if p.status=="verified":
                print("    pair pullback",p.pair_certificate(0,1).pullback())


if __name__=="__main__":
    main()
