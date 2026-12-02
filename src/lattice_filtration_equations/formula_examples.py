"""XVIII: actual formula synthesis and bounded proof rollouts."""
from .adaptive_examples import batch as gram_batch, competing_formulas, metrics
from .kernel_examples import cycle
from .deduction_examples import _start
from .compositional_deduction import deduce, expression_cost, relation_block
from .graph_completion import complete_relations, complete_from_gram, framed_gram
from .semantics import context_equal


def signed_examples():
    # A nested signed difference with common coefficient factor 3;
    # then complement; then named signed residual update.
    return (
        ("scaled-difference",_start((("a","xyzw"),("b","zw")),boundary=True),
         tuple("abd"),tuple("xyzw"),("d",),((3,-3,-3),),None),
        ("complement",_start((("a","xz"),),boundary=True),
         tuple("ad"),tuple("xyzw"),("d",),((2,2),),((2,2,2,2),)),
        ("residual-update",_start((("a","xz"),),boundary=True),
         tuple("ad"),tuple("xyzw"),("d",),((-2,2),),((-2,2,0,0),)),
        ("invalid-nesting",_start((("a","x"),("b","y")),boundary=True),
         tuple("abd"),tuple("xy"),("d",),((1,-1,-1),),None),
        ("nonunit-intersection",_start((("a","xy"),("b","xz"),("c","yz")),boundary=True),
         tuple("abcd"),tuple("xyzw"),("d",),((1,1,-1,-2),),None),
    )


def compare_signed(example):
    name,t,rows,cols,unknown,relations,residuals = example
    options = dict(residuals=residuals,eliminate=False)
    old = deduce(t,rows,cols,unknown,relations,**options)
    new = deduce(t,rows,cols,unknown,relations,compact=True,**options)
    control = complete_relations(t,rows,cols,unknown,relations,residuals=residuals)
    assert old.status==new.status==control.status
    if new.status=="unique":
        assert old.verify() and new.verify() and control.verify()
        assert context_equal(old.result,new.result) and context_equal(new.result,control.result)
        assert relation_block(new).is_isometric_embedding
        assert expression_cost(new.result)<=expression_cost(old.result)
    else:
        assert new.verify_conflict() and new.result is None
    return old,new,control


def compare_gram(ex,mode="pool"):
    old,new = ex.solve(mode),ex.solve(mode,compact=True)
    assert old.verify() and new.verify()
    assert old.status==new.status
    assert old.selected==new.selected
    if old.status=="verified":
        control = complete_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,ex.gram,
                                     max_patterns=2**len(ex.unknown))
        assert control.status=="verified"
        assert context_equal(old.result,new.result) and context_equal(new.result,control.result)
        assert framed_gram(new.result,ex.rows,ex.columns)==ex.gram
        assert new.metric_certificate().is_isometric_embedding
    else:
        assert new.result is None
    return old,new


def cycle_rollouts(limit=8,*,compact=False):
    """Bounded complete proof lookahead on the three-row cycle.

    Reorder one certified premise to the front, then use fixed scheduling.
    Every branch retains the whole pool. Select by full repaired tree cost,
    not just its first-step average. The limit bounds attempted orders,
    not time. This is an experimental control, not a general optimizer.
    """
    if type(limit) is not int or limit<1:
        raise ValueError("Expected positive rollout limit")
    ex = cycle()
    fixed = ex.solve("pool",compact=compact)
    greedy = ex.solve("adaptive",compact=compact)
    assert fixed.verify() and greedy.verify()
    rel = tuple(v.coefficients for v in fixed.selected)
    branches = [fixed.deduction]
    for i in range(1,min(limit,len(rel))):
        order = (rel[i],)+rel[:i]+rel[i+1:]
        branch = deduce(ex.term,ex.rows,ex.columns,ex.unknown,order,
                        eliminate=False,compact=compact)
        assert branch.verify() and context_equal(branch.result,fixed.result)
        assert framed_gram(branch.result,ex.rows,ex.columns)==ex.gram
        branches.append(branch)
    # The independent basis certificate of fixed verifies the very same
    # full Gram, not the redundant premise block of a rollout.
    assert fixed.metric_certificate().is_isometric_embedding
    best = min(branches,key=lambda d: expression_cost(d.result))
    return fixed,greedy,best,tuple(branches)


def _cost(d):
    return expression_cost(d.result) if d.result is not None else None


def main():
    for example in signed_examples():
        old,new,control = compare_signed(example)
        print(example[0],old.status,"patterns",old.pattern_tests,new.pattern_tests,
              "formula pairs",new.formula_pairs,"cost",_cost(old),_cost(new))
        for step in new.steps:
            print("  premise",step.premise.coefficients,"residual",step.premise.residual,
                  "rule",step.rule,"stars",tuple((u,str(s)) for u,s in step.stars))
            print("  raw",step.raw,"repaired",step.result)
    for ex in gram_batch():
        old,new = compare_gram(ex)
        print(ex.name,"fixed old/new",metrics(old),metrics(new),
              "formula pairs",new.deduction.formula_pairs if new.deduction else 0)
    for compact in (False,True):
        fixed,greedy,best,branches = cycle_rollouts(compact=compact)
        print("cycle rollout compact",compact,"costs",_cost(fixed.deduction),
              _cost(greedy.deduction),_cost(best),"orders",len(branches),
              "rollout patterns",sum(d.pattern_tests for d in branches),
              "rollout formula pairs",sum(d.formula_pairs for d in branches))
        print("  winning premises",tuple(s.premise.coefficients for s in best.steps))


if __name__=="__main__":
    main()
