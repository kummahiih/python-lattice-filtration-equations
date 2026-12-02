"""Independent target Gram examples for automatic premise discovery."""
from dataclasses import dataclass

from category_equations import from_operator
from .deduction_examples import full_adder, adder_gram, _start
from .graph_completion import complete_from_gram, framed_gram
from .kernel_deduction import program_from_gram
from .semantics import context_equal


@dataclass(frozen=True)
class GramExample:
    name: str
    term: object
    rows: tuple
    columns: tuple
    unknown: tuple
    gram: tuple
    raw_status: str
    sparse_status: str
    simultaneous_status: str
    radius: int = 2
    budget: int = 128

    def solve(self,mode="sparse",**kwargs):
        options = dict(radius=self.radius,max_combinations=self.budget)
        options.update(kwargs)
        return program_from_gram(self.term,self.rows,self.columns,self.unknown,
                                 self.gram,mode=mode,**options)

    def check(self):
        raw,sparse = self.solve("raw"),self.solve()
        control = complete_from_gram(self.term,self.rows,self.columns,self.unknown,
                                     self.gram,max_patterns=2**len(self.unknown))
        if (raw.status,sparse.status,control.status)!=(
                self.raw_status,self.sparse_status,self.simultaneous_status):
            raise AssertionError("Unexpected statuses for "+self.name)
        for p in (raw,sparse):
            if not p.verify():
                raise AssertionError("Unverified program")
            if p.status=="verified":
                if control.status!="verified" or not context_equal(p.result,control.result):
                    raise AssertionError("Different reconstructed graph")
                if not p.metric_certificate().is_isometric_embedding:
                    raise AssertionError("Typed metric certificate failed")
            elif p.result is not None:
                raise AssertionError("Nonverified program exposed a graph")
        return raw,sparse,control


def adder(*,permuted=False,radius=2,budget=128):
    # Only the observed term and frame enter the experiment, never the
    # human-provided relations or expected output from the XV example.
    ex = full_adder()
    rows,g = ex.rows,adder_gram()
    if permuted:
        order = (0,7,3,6,1,5,4,2)
        rows = tuple(rows[i] for i in order)
        g = tuple(tuple(g[i][j] for j in order) for i in order)
    return GramExample("permuted-adder" if permuted else "adder",
                       ex.term,rows,ex.columns,ex.unknown,g,
                       "stalled" if permuted else "verified","verified","verified",
                       radius,budget)


def cycle():
    # A=xy, B=yz, C=xz are observed; independently specify the counts
    # of the three singleton unknown rows and their pair intersections.
    t = _start((("a","xy"),("b","yz"),("c","xz")))
    g = ((3,1,1,1,1,0),(1,3,1,0,1,1),(1,1,3,1,0,1),
         (1,0,1,2,0,0),(1,1,0,0,2,0),(0,1,1,0,0,2))
    return GramExample("cycle",t,tuple("abcdef"),tuple("xyz"),tuple("def"),
                       g,"verified","stalled","verified")


def copies(n=7):
    rows = tuple(f"a{i}" for i in range(n))
    # Equal row counts and intersections force every row to be a copy.
    g = tuple(tuple(2+int(i==j) for j in range(n)) for i in range(n))
    return GramExample("copies",_start(((rows[0],"xz"),)),rows,tuple("xyz"),rows[1:],
                       g,"verified","verified","verified",budget=16)


def no_kernel():
    t = _start((("a","xy"),))
    return GramExample("no-kernel",t,("a","d"),("x","y"),("d",),
                       ((3,1),(1,2)),"stalled","stalled","underdetermined_by_kernel")


def fractional():
    t = _start((("a","xyzw"),))
    return GramExample("fractional",t,("a","d"),tuple("xyzw"),("d",),
                       ((5,2),(2,2)),"infeasible","infeasible","infeasible")


def wrong_metric():
    t = _start((("a","xz"),("b","yz")))
    return GramExample("same-kernel-wrong-gram",t,("a","b","d","e"),tuple("xyzw"),("d","e"),
                       ((3,1,1,1),(1,3,1,1),(1,1,7,-2),(1,1,-2,3)),
                       "inconsistent_gram","inconsistent_gram","inconsistent_gram")


def wrong_known():
    t = _start((("a","xy"),))
    return GramExample("wrong-known-block",t,("a","d"),("x","y"),("d",),
                       ((2,0),(0,3)),"inconsistent_known_block",
                       "inconsistent_known_block","inconsistent_known_block")


def batch():
    return (adder(),adder(permuted=True),cycle(),copies(),no_kernel(),
            fractional(),wrong_metric(),wrong_known())


def main():
    for ex in batch():
        raw,sparse,control = ex.check()
        print(ex.name,"simultaneous",control.status)
        for program in (raw,sparse):
            d = program.deduction
            g = program.discovery
            print(" ",program.mode,program.status,"rank",len(g.basis),"combinations",g.examined,
                  "candidates",len(g.candidates),"exhausted",g.exhausted,
                  "patterns",d.pattern_tests if d else 0,
                  "steps",len(d.steps) if d else 0)
            for v in program.selected:
                print("    relation",v.coefficients,"weights",v.weights,
                      "divisor",v.divisor,"norm",v.norm)
            if d:
                for step in d.steps:
                    print("    ",step.rule,step.inferred,"from",step.premise.coefficients)
                    for u,star in step.stars:
                        print("       ",u,":",star)
            if program.status=="verified":
                print("    full Gram verified",framed_gram(program.result,ex.rows,ex.columns)==ex.gram)
                print("    typed relation block",program.metric_certificate().pullback())
        if ex.name in ("adder","permuted-adder","cycle"):
            alt = ex.solve("raw",eliminate=True)
            print("  raw+elimination",alt.status,"patterns",alt.deduction.pattern_tests)
            pool = ex.solve("pool")
            assert pool.status=="verified" and pool.verify()
            assert context_equal(pool.result,control.result)
            assert pool.metric_certificate().is_isometric_embedding
            print("  pool",pool.status,"premises",len(pool.selected),
                  "patterns",pool.deduction.pattern_tests,
                  "rules",tuple(s.rule for s in pool.deduction.steps))
        print("  simultaneous patterns",control.completion.pattern_tests if control.completion else 0)


if __name__=="__main__":
    main()
