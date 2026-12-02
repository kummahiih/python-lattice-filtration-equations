"""XVII: matched scheduling controls over actual category deductions."""
from itertools import product

from .compositional_deduction import expression_cost
from .deduction_examples import _start
from .graph_completion import complete_from_gram, framed_gram
from .kernel_examples import GramExample, adder, cycle, no_kernel, fractional, wrong_metric, wrong_known
from .semantics import context_equal


def four_input():
    # Three cascaded carry stages. Only the four input stars are supplied.
    # The target Gram is specified by independent truth-count functions.
    rows = ("a","b","c","d","s","h","p","k","t","j")
    bits = tuple(product((0,1),repeat=4))
    columns = tuple("".join(map(str,v)) for v in bits)
    def truth(a,b,c,d):
        return (a,b,c,d,(a+b)%2,(a+b)//2,(a+b+c)%2,
                ((a+b)%2+c)//2,(a+b+c+d)%2,((a+b+c)%2+d)//2)
    signatures = tuple(truth(*v) for v in bits)
    gram = tuple(tuple(sum(v[i]*v[j] for v in signatures)+int(i==j)
                       for j in range(len(rows))) for i in range(len(rows)))
    term = _start(tuple((u,tuple(v for v in columns if v[i]=="1"))
                        for i,u in enumerate(rows[:4])),boundary=True)
    return GramExample("four-input",term,rows,columns,rows[4:],gram,
                       "verified","verified","verified")


def competing_formulas():
    rows = ("c","e","a","b","d")
    columns = tuple("xyzw")
    term = _start((("c","x"),("e","y"),("a","xyzw"),("b","zw")),boundary=True)
    # Independent counts: D has size two and is disjoint from B.
    gram = ((2,0,1,0,1),(0,2,1,0,1),(1,1,5,2,2),
            (0,0,2,3,0),(1,1,2,0,3))
    return GramExample("competing-formulas",term,rows,columns,("d",),gram,
                       "verified","verified","verified")


def nonempty_stall():
    # A=xy is observed. D and E are disjoint singletons but neither
    # their Gram nor their sum tells which singleton is which.
    term = _start((("a","xy"),))
    gram = ((3,1,1),(1,2,0),(1,0,2))
    return GramExample("nonempty-stall",term,tuple("ade"),tuple("xy"),
                       tuple("de"),gram,"stalled","stalled",
                       "underdetermined_by_kernel")


def metrics(program):
    d = program.deduction
    return (program.status,program.discovery.examined,
            d.pattern_tests if d else 0,
            len(d.steps) if d else 0,
            sum(expression_cost(star) for s in d.steps for _,star in s.stars) if d else 0,
            expression_cost(program.result) if program.result is not None else None)


def compare(ex):
    modes = (("raw",False),("sparse",False),("pool",False),
             ("adaptive",False),("raw",True))
    programs = tuple(ex.solve(mode,eliminate=elim) for mode,elim in modes)
    control = complete_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,ex.gram,
                                 max_patterns=2**len(ex.unknown))
    for p in programs:
        assert p.verify()
        if p.status=="verified":
            assert control.status=="verified"
            assert context_equal(p.result,control.result)
            assert framed_gram(p.result,ex.rows,ex.columns)==ex.gram
            assert p.metric_certificate().is_isometric_embedding
        else:
            assert p.result is None
    assert programs[2].selected==programs[3].selected
    assert programs[2].discovery.examined==programs[3].discovery.examined
    return programs,control


def batch():
    return (adder(),adder(permuted=True),cycle(),four_input(),competing_formulas(),
            no_kernel(),nonempty_stall(),fractional(),wrong_metric(),wrong_known())


def main():
    for ex in batch():
        programs,control = compare(ex)
        print(ex.name,"observed",ex.term)
        print("  status, combinations, patterns, steps, star cost, final cost")
        for label,p in zip(("raw","sparse","pool","adaptive","raw+elimination"),programs):
            print(" ",label,metrics(p))
        print("  simultaneous",control.status,
              control.completion.pattern_tests if control.completion else 0)
        adaptive = programs[3]
        if adaptive.deduction:
            for step in adaptive.deduction.steps:
                rel = next(v for v in adaptive.selected
                           if v.coefficients==step.premise.coefficients)
                print("  premise",rel.coefficients,"weights",rel.weights,
                      "divisor",rel.divisor,"norm",rel.norm,"rule",step.rule)
                for u,star in step.stars:
                    print("    ",u,":",star)
                print("    raw append",step.raw)
                print("    repaired",step.result)
        if adaptive.status=="verified":
            print("  full Gram and independent metric basis verified",
                  adaptive.metric_certificate().pullback())


if __name__=="__main__":
    main()
