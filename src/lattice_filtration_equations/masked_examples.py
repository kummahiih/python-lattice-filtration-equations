"""XIX: partial positive and negative observations and Gram propagation."""
from dataclasses import dataclass
from itertools import product

from .deduction_examples import _start
from .graph_completion import _edges
from .masked_deduction import observe, solve_masked, kernel_control, full_gram_control
from .compositional_deduction import expression_cost


@dataclass(frozen=True)
class Example:
    name: str
    observation: object
    gram: tuple
    expected: str
    full_count: int
    diagonal: bool = True
    max_patterns: int = 256


def split(bit=None,*,zero_column=False):
    # A={x,y}; D,E are complementary singleton neighborhoods.
    # Gram independent of which singleton is labeled D.
    rows,cols = tuple("ade"),tuple("xyz" if zero_column else "xy")
    observed = [("a","xy")]
    known = {("a",v) for v in cols}
    if bit is not None:
        known.add(("d","x"))
        if bit:
            observed.append(("d","x"))
    t = _start(observed,boundary=True)
    gram = ((3,1,1),(1,2,0),(1,0,2))
    return Example("unmasked" if bit is None else "positive" if bit else "negative",
                   observe(t,rows,cols,known),gram,
                   "stalled" if bit is None else "verified",2 if bit is None else 1)


def weighted_consensus(bit=None):
    """Two columns still ambiguous, but their carry bits must vanish.

    Target Gram is obtained from seven independently specified allowed
    signatures of a+b=d+e+2f. Observe all inputs and all other output
    columns. The two a=1,b=0 columns have interchangeable D,E labels.
    """
    rows,cols = tuple("abdef"),tuple("uvwxyzt")
    signatures = (
        (0,0,0,0,0), (0,1,1,0,0), (0,1,0,1,0),
        (1,0,1,0,0), (1,0,0,1,0),
        (1,1,1,1,0), (1,1,0,0,1),
    )
    gram = tuple(tuple(sum(bits[i]*bits[j] for bits in signatures)+int(i==j)
                       for j in range(len(rows))) for i in range(len(rows)))
    known = {(u,v) for u in rows for v in cols if u in "ab" or v not in "xy"}
    if bit is not None:
        known.add(("d","x"))
    observed = [(u,v) for i,u in enumerate(rows) for j,v in enumerate(cols)
                if (u,v) in known and
                (bit if (u,v)==("d","x") and bit is not None else signatures[j][i])]
    obs = observe(_start(observed,boundary=True),rows,cols,known)
    return Example("weighted-consensus" if bit is None else "weighted-observed",
                   obs,gram,"stalled" if bit is None else "verified",
                   2 if bit is None else 1)


def batch():
    positive = split(1)
    o,g = positive.observation,positive.gram
    # Incompatible observed positives violate disjointness.
    t = _start((("a","xy"),("d","x"),("e","x")),boundary=True)
    bad = observe(t,o.rows,o.columns,o.known|{("e","x")})
    # Unique full assignment but wrong pair overlap; diagonal alone
    # agrees, and this positive-definite unregularized Gram has no kernel.
    t = _start((("a","x"),("b","x")),boundary=True)
    wrong = observe(t,tuple("ab"),tuple("xy"),product("ab","xy"))
    # No kernel; cardinality alone can determine remaining zero.
    t = _start((("a","x"),("b","y")),boundary=True)
    card = observe(t,tuple("ab"),tuple("xy"),{("a","x"),("b","y")})
    # Empty known domain and insufficient local width, but a full-Gram
    # realization exists (not certified by the local search).
    t = _start((),boundary=True)
    wide = observe(t,tuple("ade"),tuple("xy"),())
    return (split(),positive,split(0),
            Example("kernel-only",o,g,"stalled",1,False),
            split(zero_column=True),
            Example("contradiction",bad,g,"infeasible",0),
            Example("wrong-overlap",wrong,((2,0),(0,2)),"inconsistent_gram",0),
            Example("cardinality-only",card,((2,0),(0,2)),"verified",1),
            Example("width-limited",wide,g,"stalled",2,False,1),
            weighted_consensus(),weighted_consensus(1))


def check(ex,mode="raw"):
    obs = ex.observation
    p = solve_masked(obs,ex.gram,mode=mode,diagonal=ex.diagonal,max_patterns=ex.max_patterns)
    k = kernel_control(obs,p.discovery)
    full = full_gram_control(obs,ex.gram)
    assert p.verify() and p.status==ex.expected
    assert full.count==ex.full_count
    if p.status=="verified":
        assert full.status=="unique"
        assert frozenset(e for e in _edges(p.result) if e in obs.frame)==full.positives
        certificate = p.metric_certificate()
        assert certificate is None if not p.discovery.basis else certificate.is_isometric_embedding
    else:
        assert p.result is None
        if p.status in ("infeasible","inconsistent_gram"):
            assert full.count==0
    return p,k,full


def main():
    for ex in batch():
        p,k,full = check(ex)
        print(ex.name,"status",p.status,"kernel",k.count,"full Gram",full.count,
              "patterns",p.pattern_tests,"diagonal checks",p.diagonal_tests,
              "formula cells",p.formula_cells,"kernel control patterns",k.tests,
              "full assignments",full.tests,"cost",expression_cost(p.result) if p.result else None)
        print("  original",ex.observation.term,"known",sorted(ex.observation.initial().items()))
        for s in p.steps:
            print("  ",s.kind,s.index,s.forced,s.labels)
            if s.kind=="kernel":
                rel = p.selected[s.index]
                print("    relation",rel.coefficients,"weights",rel.weights,"divisor",rel.divisor)
            for u,star in s.stars:
                print("    ",u,":",star)
            print("    raw",s.raw,"repaired",s.result)
        print("  final known",sorted(p.known_after.items()))
        if p.status=="verified" and p.discovery.basis:
            print("  typed pullback",p.metric_certificate().pullback())


if __name__=="__main__":
    main()
