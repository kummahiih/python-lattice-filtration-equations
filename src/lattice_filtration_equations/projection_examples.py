"""XXI: projection gains, independently checked even on stalled prefixes."""
from dataclasses import dataclass
from itertools import product

from .deduction_examples import _start
from .masked_deduction import observe
from .overlap_deduction import solve_overlap
from .overlap_examples import batch as prior_batch
from .graph_completion import _edges
from .compositional_deduction import expression_cost


@dataclass(frozen=True)
class Example:
    name: str
    observation: object
    gram: tuple
    count: int
    max_patterns: int = 256
    max_assignments: int = 4096


def positive_example():
    """Target independently specified by six allowed weighted signatures."""
    rows,cols = tuple("abdef"),tuple("xyzwts")
    truth = ((1,0,0,1,0),(0,1,0,1,0),(0,1,0,1,0),
             (1,0,1,0,0),(1,1,0,0,1),(1,1,1,1,0))
    gram = tuple(tuple(sum(x[i]*x[j] for x in truth)+int(i==j)
                       for j in range(len(rows))) for i in range(len(rows)))
    mask = ((1,0,None,None,0),(None,None,0,None,0),(0,None,None,1,0),
            (None,None,None,None,0),(1,None,0,None,1),(None,1,1,None,0))
    known = {(u,v) for j,v in enumerate(cols) for i,u in enumerate(rows)
             if mask[j][i] is not None}
    observed = [(u,v) for j,v in enumerate(cols) for i,u in enumerate(rows)
                if mask[j][i]==1]
    obs = observe(_start(observed,boundary=True),rows,cols,known)
    return Example("positive-projection",obs,gram,3,max_assignments=32768)


def full_realizations(obs,gram,*,regularizer=1,max_assignments=4096):
    """Independent exhaustive control, retaining every small full solution.

    No kernel or projection enumeration is used. A cap failure is
    explicit and cannot be mistaken for an empty solution set.
    """
    initial = obs.initial()
    missing = tuple(p for p in obs.frame if p not in initial)
    if 2**len(missing)>max_assignments:
        return None,0
    solutions = []
    for bits in product((0,1),repeat=len(missing)):
        a = dict(initial)
        a.update(zip(missing,bits))
        actual = tuple(tuple(sum(a[u,v]*a[w,v] for v in obs.columns)
                             +regularizer*int(i==j) for j,w in enumerate(obs.rows))
                       for i,u in enumerate(obs.rows))
        if actual==gram:
            solutions.append(a)
    return tuple(solutions),2**len(missing)


def check_prefix(program,solutions):
    """Verify every inferred bit/product against ALL full realizations."""
    assert program.verify()
    if solutions is None:
        raise ValueError("Oracle budget exceeded")
    for a in solutions:
        assert all(a[u,v]==b for (u,v),b in program.known_after.items())
        assert all(a[u,v]*a[w,v]==b for (u,w,v),b in program.products_after.items())
    if program.status=="verified":
        assert len(solutions)==1
        obs = program.observation
        assert frozenset(p for p,b in solutions[0].items() if b)==_edges(program.result)&frozenset(obs.frame)
        assert program.pair_certificate(0,1).is_isometric_embedding
        if program.discovery.basis:
            assert program.metric_certificate().is_isometric_embedding
    elif program.status in ("infeasible","inconsistent_gram"):
        assert not solutions and program.result is None
    else:
        assert program.status=="stalled" and program.result is None


def batch():
    ex = positive_example()
    prior = tuple(Example(e.name,e.observation,e.gram,e.count,e.max_patterns,e.max_assignments)
                  for e in prior_batch())
    return (ex,Example("positive-cap-one",ex.observation,ex.gram,ex.count,1,ex.max_assignments))+prior


def check(ex):
    modes = ("off","bits","relational","projected")
    solutions,tests = full_realizations(ex.observation,ex.gram,max_assignments=ex.max_assignments)
    assert solutions is not None and len(solutions)==ex.count
    programs = tuple(solve_overlap(ex.observation,ex.gram,overlap_mode=m,
                                   max_patterns=ex.max_patterns) for m in modes)
    for p in programs:
        check_prefix(p,solutions)
    return programs,solutions,tests


def main():
    for ex in batch():
        programs,solutions,tests = check(ex)
        print(ex.name,"full assignments",tests,"solutions",len(solutions))
        for p in programs:
            print("  ",p.overlap_mode,p.status,"known",len(p.known_after),
                  "products",len(p.products_after),"patterns",p.pattern_tests,
                  "projection patterns",p.projection_tests,"diagonals",p.diagonal_tests,
                  "pair scans",p.pair_tests,"cells",p.formula_cells,
                  "cost",expression_cost(p.result) if p.result is not None else None)
        for s in programs[-1].steps:
            print("    ",s.inference.kind,s.inference.index,s.inference.forced,
                  s.inference.products,s.inference.bounds,s.labels)
            if s.inference.projection:
                e = s.inference.projection
                print("      pair",e.pair,"target",e.target,"prior",e.prior,"projected",e.domains)
                for record in e.local:
                    if record.domain != (0,1):
                        print("      ",record)
            for u,star in s.stars:
                print("      ",u,":",star)
            print("      raw",s.raw,"repaired",s.result)


if __name__=="__main__":
    main()
