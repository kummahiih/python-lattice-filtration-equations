"""Executable batch: compositional category-equation deductions."""
from dataclasses import dataclass

from category_equations import from_operator
from .compositional_deduction import deduce, relation_block
from .graph_completion import complete_relations, complete_from_gram, framed_gram
from .semantics import context_equal


@dataclass(frozen=True)
class Example:
    name: str
    term: object
    rows: tuple
    columns: tuple
    unknown: tuple
    relations: tuple
    expected_status: str
    expected_count: int
    expected: tuple = ()
    residuals: tuple | None = None
    local_width: int = 2
    eliminate: bool = True

    def solve(self):
        return deduce(self.term,self.rows,self.columns,self.unknown,self.relations,
                      residuals=self.residuals,max_local_unknown=self.local_width,
                      eliminate=self.eliminate)

    def control(self):
        return complete_relations(self.term,self.rows,self.columns,self.unknown,
                                  self.relations,residuals=self.residuals,
                                  max_patterns=2**len(self.unknown))

    def check(self):
        result,control = self.solve(),self.control()
        if (result.status!=self.expected_status or control.count!=self.expected_count
                or not result.verify_prefix()):
            raise AssertionError("Unexpected example outcome: "+self.name)
        if result.status=="unique":
            found = dict(u_ns for s in result.steps for u_ns in s.inferred)
            if (not result.verify() or not control.verify()
                    or not context_equal(result.result,control.result)
                    or tuple((u,found[u]) for u in self.unknown)!=self.expected):
                raise AssertionError("Unexpected completed graph: "+self.name)
        elif result.status=="infeasible":
            if not result.verify_conflict() or result.result is not None:
                raise AssertionError("Unverified contradiction")
        elif result.result is not None:
            raise AssertionError("Stalled search must not guess")
        return result,control


def _start(observed,*,boundary=False):
    I,O,C = from_operator(lambda a,b: None)
    term = C(I)
    for u,ns in observed:
        term = term+C(u)*C(*ns)
    if boundary:
        term = term*O+O*C("loose")+C("rest")*C("outside")
    return term


def _coeff(rows,*pairs):
    weights = dict(pairs)
    return tuple(weights.get(u,0) for u in rows)


def balanced_chain():
    rows,cols = tuple("abcgde"),tuple("xyzw")
    term = _start((("a","xy"),("b","zw"),("c","xz"),("g","yz")),boundary=True)
    rel = (_coeff(rows,("a",1),("b",1),("c",-1),("d",-1)),
           _coeff(rows,("d",1),("c",1),("g",-1),("e",-1)))
    return Example("balanced-chain",term,rows,cols,("d","e"),rel,"unique",1,
                   (("d",("y","w")),("e",("x","w"))))


def full_adder():
    rows = ("a","b","c","s","h","p","k","m")
    cols = tuple(f"{i:03b}" for i in range(8))
    term = _start(tuple((u,tuple(v for v in cols if v[j]=="1"))
                        for j,u in enumerate(rows[:3])),boundary=True)
    r1 = _coeff(rows,("a",1),("b",1),("s",-1),("h",-2))
    r2 = _coeff(rows,("s",1),("c",1),("p",-1),("k",-2))
    r3 = _coeff(rows,("h",1),("k",1),("m",-1))
    # Reverse dependency order deliberately.
    rel = (r3,r2,r1)
    expected = (("s",("010","011","100","101")),("h",("110","111")),
                ("p",("001","010","100","111")),("k",("011","101")),
                ("m",("011","101","110","111")))
    return Example("full-adder",term,rows,cols,rows[3:],rel,"unique",1,expected)


def adder_gram():
    """Target counts from the eight equally weighted input truth signatures.

    This matrix is specified separately from the sequential solver.
    """
    return ((5,2,2,2,2,2,1,3),
            (2,5,2,2,2,2,1,3),
            (2,2,5,2,1,2,2,3),
            (2,2,2,5,0,2,2,2),
            (2,2,1,0,3,1,0,2),
            (2,2,2,2,1,5,0,1),
            (1,1,2,2,0,0,3,2),
            (3,3,3,2,2,1,2,5))


def cyclic_system(*,eliminate=True):
    rows,cols = tuple("abcdef"),tuple("xyz")
    term = _start((("a","xy"),("b","yz"),("c","xz")))
    rel = (_coeff(rows,("a",1),("d",-1),("e",-1)),
           _coeff(rows,("b",1),("e",-1),("f",-1)),
           _coeff(rows,("c",1),("d",-1),("f",-1)))
    return Example("cycle-eliminated" if eliminate else "cycle-local-only",
                   term,rows,cols,rows[3:],rel,"unique" if eliminate else "stalled",
                   1,(("d",("x",)),("e",("y",)),("f",("z",))),eliminate=eliminate)


def ambiguous():
    return Example("ambiguous",_start((("a","xy"),)),tuple("ade"),tuple("xy"),
                   ("d","e"),((1,-1,-1),),"stalled",4)


def contradiction():
    return Example("late-contradiction",_start((("a","x"),)),tuple("ade"),("x",),
                   ("d","e"),((1,-1,0),(0,1,-1),(0,0,1)),"infeasible",0)


def residual_chain():
    rows,cols = tuple("adef"),tuple("xyz")
    rel = ((1,-1,0,0),(0,1,-1,0),(0,0,1,-1))
    res = ((1,-1,0),(0,1,0),(0,0,-1))
    return Example("residual-empty-row",_start((("a","x"),),boundary=True),
                   rows,cols,rows[1:],rel,"unique",1,
                   (("d",("y",)),("e",()),("f",("z",))),res)


def copy_chain(length=10):
    rows = tuple(f"a{i}" for i in range(length+1))
    rel = tuple(_coeff(rows,(rows[i],1),(rows[i+1],-1))
                for i in reversed(range(length)))
    return Example("copy-chain",_start(((rows[0],"xz"),)),rows,tuple("xyz"),
                   rows[1:],rel,"unique",1,tuple((u,("x","z")) for u in rows[1:]),
                   local_width=1)


def bounded_binary():
    rows,cols = tuple("abcdef"),tuple(f"{i:03b}" for i in range(8))
    term = _start(tuple((u,tuple(v for v in cols if v[j]=="1"))
                        for j,u in enumerate(rows[:3])))
    return Example("width-limited",term,rows,cols,rows[3:],((1,1,1,-1,-2,-4),),
                   "stalled",1)


def batch():
    return (balanced_chain(),full_adder(),cyclic_system(),cyclic_system(eliminate=False),
            ambiguous(),contradiction(),residual_chain(),copy_chain(),bounded_binary())


def main():
    for ex in batch():
        result,control = ex.check()
        print(ex.name,result.status,"global",control.status,"count",control.count,
              "steps",len(result.steps),"patterns",result.pattern_tests,control.pattern_tests)
        print("  Observed:",ex.term)
        for step in result.steps:
            print("  Premise:",step.premise.coefficients,"residual",step.premise.residual,
                  "from",step.premise.weights,"rule",step.rule)
            for u,star in step.stars:
                print("    ",u,":",star)
            print("    inferred",step.inferred,"boundary repaired",
                  step.result.sinks==ex.term.sinks and step.result.sources==ex.term.sources)
        if ex.name=="full-adder":
            block = relation_block(result)
            assert block.is_isometric_embedding
            inverse = complete_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,adder_gram())
            assert inverse.status=="verified" and context_equal(result.result,inverse.result)
            print("  Joint relation Gram:",block.pullback())
            print("  Independent target Gram verified:",
                  framed_gram(result.result,ex.rows,ex.columns)==adder_gram())


if __name__=="__main__":
    main()
