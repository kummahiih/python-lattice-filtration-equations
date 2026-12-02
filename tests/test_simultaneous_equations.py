import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame,State,finite_states
from lattice_filtration_equations.categorical_completion import KaroubiArrow
from lattice_filtration_equations.hom_enrichment import dependencies,ZeroArrow,PASS
from lattice_filtration_equations.simultaneous_equations import (
    Unknown,ProductBound,System,compile_pair,top,PRESENT,lifted_meet,
)
from lattice_filtration_equations.simultaneous_equations_examples import (
    exhaustive,end,unary_example,empty_obstruction,rectangle_example,
)


class SimultaneousEquationsTests(unittest.TestCase):
    def test_singleton_actual_tables(self):
        self.assertEqual(exhaustive(),
            (9338,159902,103329,3087,6251,8082,6251,17080,3240,4981,7280))

    def test_unary_intersection_and_obstruction(self):
        sys,r,a,b,i = unary_example()
        self.assertTrue(r.feasible)
        self.assertEqual(len(r.restrictions),2)
        self.assertEqual(r.greatest,(i,))
        self.assertEqual(sys.maximize(),(i,))
        f = i.source.frame
        for s in finite_states(f):
            v = ZeroArrow.lift(KaroubiArrow(i.source,i.target,s))
            self.assertEqual(sys.feasible((v,)),v.leq(i))
        z = end(f,f.bottom)
        bad = System((Unknown(i.source,i.target,lower=z),),(ProductBound(b,0,z),))
        result = bad.analyze()
        self.assertFalse(result.feasible)
        self.assertEqual(result.obstruction.kind,"interval")
        self.assertEqual(result.restrictions[0].residual.plan.constant_missing,{("left","x")})
        with self.assertRaises(ValueError):
            bad.maximize()

    def test_empty_minimal_obstruction_and_three_variables(self):
        sys,r,x,y = empty_obstruction()
        self.assertTrue(sys.feasible(x) and sys.feasible(y))
        self.assertFalse(sys.feasible(r.projections))
        i,z = x
        v = Unknown(i.source,i.target,lower=z)
        triangle = System((v,v,v),tuple(ProductBound(a,b,z)
                          for a,b in ((0,1),(1,2),(0,2))))
        self.assertEqual(triangle.analyze().projections,(i,i,i))
        self.assertIsNone(triangle.analyze().greatest)
        for k in range(3):
            order = (k,)+tuple(j for j in range(3) if j!=k)
            expected = tuple(i if j==k else z for j in range(3))
            self.assertEqual(triangle.maximize(order=order),expected)

    def test_two_label_rectangle_conflicts(self):
        sys,r,plan = rectangle_example()
        l,v = plan.left,plan.right
        f = l.source.frame
        z = end(f,f.bottom)
        left = [end(f,f.O*f.C(*s)) for s in ((),("a",),("b",),("a","b"))]
        right = [end(f,f.C(*s)*f.O) for s in ((),("a",),("b",),("a","b"))]
        pairs = tuple(product(left,right))
        feasible = [p for p in pairs if sys.feasible(p)]
        maxima = [p for p in feasible if not any(p!=q and
                  p[0].leq(q[0]) and p[1].leq(q[1]) for q in feasible)]
        self.assertEqual(set(maxima),{(l,z),(z,v),(left[1],right[1]),(left[2],right[2])})
        self.assertEqual(len(feasible),9)
        for a,b in pairs:
            self.assertEqual(plan.check(a,b),sys.feasible((a,b)))
            self.assertFalse(plan.check(a,b,exact=True))
        self.assertEqual(sys.maximize(order=(0,1)),(l,z))
        self.assertEqual(sys.maximize(order=(1,0)),(z,v))
        self.assertEqual(sys.maximize(seed=(left[1],right[1])),(left[1],right[1]))
        self.assertEqual({m for _,_,m in plan.conflicts},
                         {frozenset({("edge","a","b")}),frozenset({("edge","b","a")})})

    def test_actual_generator_cover_including_zero(self):
        f = Frame(("x",))
        i = end(f,f.unit)
        cap = top(i.source,i.target)
        d = dependencies(i.source,i.target)
        arrows = [ZeroArrow(i.source,i.target)]+[ZeroArrow.lift(d.arrow(k)) for k in d.ideals()]
        h = end(f,f.term(State(frozenset(),frozenset(),frozenset({("x","x")}))))
        for bound in (h,ZeroArrow(i.source,i.target)):
            plan = compile_pair(cap,cap,bound)
            for x,y in product(arrows,repeat=2):
                out = x.then(y)
                self.assertEqual(plan.check(x,y),out.leq(bound))
                self.assertEqual(plan.check(x,y,exact=True),out==bound)
        self.assertFalse(compile_pair(ZeroArrow(i.source,i.target),cap,h).check(
            ZeroArrow(i.source,i.target),cap,exact=True))

    def test_typing_and_fixed_failure(self):
        sys,r,a,b,i = unary_example()
        v = sys.variables[0]
        with self.assertRaises(ValueError):
            System((v,),(ProductBound(0,0,i),))
        with self.assertRaises(ValueError):
            System((v,),(ProductBound(1,b,b),))
        with self.assertRaises(ValueError):
            sys.maximize(order=())
        z = end(i.source.frame,i.source.frame.bottom)
        fixed = System((),(ProductBound(a,b,z),))
        self.assertFalse(fixed.analyze().feasible)
        self.assertEqual(fixed.analyze().obstruction.kind,"product")
        self.assertEqual(System((),()).analyze().greatest,())


if __name__=="__main__":
    unittest.main()
