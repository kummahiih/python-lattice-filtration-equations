import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame,State
from lattice_filtration_equations.categorical_completion import KaroubiObject
from lattice_filtration_equations.hom_enrichment import ZeroArrow,PASS
from lattice_filtration_equations.simultaneous_equations import Unknown,PRESENT,generator_keys
from lattice_filtration_equations.exact_equations import Equation,ExactSystem,square_interval
from lattice_filtration_equations.exact_equations_examples import (
    exhaustive,shared_cover,square_obstruction,two_label_roots,arrow,
)


class ExactEquationsTests(unittest.TestCase):
    def test_all_singleton_squares(self):
        self.assertEqual(exhaustive(),(70,570,245,70,68,2,2))

    def test_shared_exact_minima(self):
        f,r,lo,h = shared_cover()
        brute = {xs for xs in product((lo,h),repeat=3) if f.system.check(xs)}
        self.assertEqual(set(r.solutions),brute)
        edge = ("edge","x","x")
        y,n,trace,bad = f.propagate(no={(1,edge)})
        self.assertIsNone(bad)
        self.assertIn((0,edge),y)
        self.assertIn((2,edge),y)
        self.assertTrue(any(reason[0]=="required output" for _,reason in trace))
        self.assertIsNotNone(f.propagate(no={(0,edge),(1,edge)})[3])
        self.assertEqual(len(f.search(negative={(1,edge)}).solutions),1)

    def test_decode_single_pass_selection(self):
        f, _, lo, h = shared_cover()
        for selection, expected in ((f.atoms, (h, h, h)),
                                    (f.required | {(1, ("edge", "x", "x"))}, (lo, h, lo))):
            with self.subTest(selection=selection):
                self.assertEqual(f.decode(tuple(selection)), expected)
                values = f.decode(iter(selection))
                self.assertEqual(values, expected)
                self.assertTrue(f.system.check(values))

    def test_square_conflict_and_observations(self):
        f,r,h = square_obstruction()
        self.assertEqual(len(r.extrema()),2)
        left,right = (0,("left","x")),(0,("right","x"))
        self.assertTrue(any(term=={left,right} for _,term,_ in f.conflicts))
        y,n,_,bad = f.propagate(yes={left})
        self.assertIsNone(bad)
        self.assertIn(right,n)
        self.assertEqual(f.maximize_upper(positive={left}),f.decode(y))
        self.assertIsNone(f.maximize_upper(positive={left,right}))

    def test_two_label_root_interval(self):
        lo,hi,r = two_label_roots()
        self.assertEqual(lo.ordinary.state.edges,frozenset())
        self.assertEqual(len(hi.ordinary.state.edges),4)
        self.assertEqual(len(r.solutions),16)
        self.assertTrue(all(x.then(x)==hi for (x,) in r.solutions))

    def test_zero_fixed_operands_and_budget(self):
        f = Frame(())
        p = KaroubiObject(f,f.state(f.unit))
        z = ZeroArrow(p,p)
        i = ZeroArrow.identity(p)
        lo = arrow(p,State(frozenset(),frozenset(),frozenset()))
        v = Unknown(p,p)
        for h in (z,lo,i):
            for a in (z,lo,i):
                for left in (True,False):
                    c = Equation(a,0,h) if left else Equation(0,a,h)
                    sys = ExactSystem((v,),(c,))
                    result = sys.compile().search()
                    self.assertTrue(result.complete)
                    self.assertEqual(set(result.solutions),{(x,) for x in (z,lo,i)
                                                          if sys.check((x,))})
        sys = ExactSystem((v,),(Equation(z,i,i),))
        self.assertEqual(sys.compile().search().solutions,())
        f = ExactSystem((v,),()).compile()
        r = f.search(budget=0)
        self.assertFalse(r.complete)
        self.assertEqual(r.nodes,0)
        with self.assertRaises(ValueError):
            r.extrema()
        self.assertEqual(square_interval(z),(z,z))

    def test_diagonal_and_invalid_interval(self):
        f = Frame(())
        p = KaroubiObject(f,f.state(f.unit))
        lo = arrow(p,State(frozenset(),frozenset(),frozenset()))
        i = ZeroArrow.identity(p)
        v = Unknown(p,p,lo,i)
        plan = ExactSystem((v,),(Equation(0,0,lo,False),)).compile()
        self.assertTrue(any(term=={(0,PASS)} for _,term,_ in plan.conflicts))
        self.assertIn((0,PASS),plan.propagate()[1])
        self.assertEqual(plan.maximize_upper(),(lo,))
        bad = ExactSystem((Unknown(p,p,i,lo),),()).compile()
        self.assertIsNotNone(bad.propagate()[3])
        self.assertEqual(bad.search().solutions,())


if __name__=="__main__":
    unittest.main()
