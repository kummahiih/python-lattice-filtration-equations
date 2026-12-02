import unittest

from lattice_filtration_equations.square_closure_examples import examples,exhaustive
from lattice_filtration_equations.square_closure import (
    admissible,square,quotient_product,quotient_join,exclusion_witness)
from lattice_filtration_equations.categorical_foundations import Frame,State
from lattice_filtration_equations.categorical_completion import KaroubiObject,KaroubiArrow
from lattice_filtration_equations.hom_enrichment import ZeroArrow


class SquareClosureTests(unittest.TestCase):
    def test_singleton_actual_tables(self):
        self.assertEqual(exhaustive(),(70,69,1,570,4,8,8,537))

    def test_actual_terms_and_metric_obstruction(self):
        a,b,x,z,y = examples()
        self.assertEqual(quotient_join(a,b),square(x))
        self.assertEqual(quotient_product(square(x),square(y)),square(x.then(y)))
        with self.assertRaises(ValueError):
            quotient_product(square(x),z)

    def test_two_label_typed_witness(self):
        f = Frame(("a","b"))
        e = f.state(f.C("a",f.I)*f.C("a",f.I))
        p = KaroubiObject(f,e)
        x = ZeroArrow.lift(KaroubiArrow(p,p,State(e.sinks,e.sources,e.edges)))
        self.assertFalse(admissible(x))
        y,edge = exclusion_witness(x)
        self.assertEqual(edge,("b","b"))
        self.assertTrue(admissible(y))
        self.assertFalse(square(x).then(square(y)).leq(square(x.then(y))))
        self.assertFalse(square(y).then(square(x)).leq(square(y.then(x))))

    def test_empty_frame(self):
        f = Frame(())
        p = KaroubiObject(f,f.state(f.unit))
        x = ZeroArrow.lift(KaroubiArrow(p,p,f.state(f.bottom)))
        self.assertTrue(admissible(x))
        self.assertEqual(square(x),x)
        self.assertIsNone(exclusion_witness(x))


if __name__=="__main__":
    unittest.main()
