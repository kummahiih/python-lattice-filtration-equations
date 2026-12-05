import unittest
from dataclasses import replace
from fractions import Fraction as F
from category_equations import from_operator
from lattice_filtration_equations.transformations import Lattice,identity_matrix
from lattice_filtration_equations.lazy_lattice import lazy_lattice
from lattice_filtration_equations.euclidean_minima import successive_minima
from lattice_filtration_equations.length_synthesis import (
    synthesize_lengths,synthesize_incidence_lengths,_primitive,
)


class SynthesisTests(unittest.TestCase):
    def assert_reference(self,L,result):
        state = result.check()
        self.assertEqual(state.lattice,L)
        self.assertTrue(result.verify())
        actual = successive_minima(L).squared_minima
        for interval,v in zip(state.intervals,actual):
            self.assertLessEqual(interval.lower.compare(v),0)
            self.assertLessEqual(v,interval.upper)
            if interval.exact:
                self.assertEqual(v,interval.upper)

    def test_exact_diagonal_and_oblique(self):
        for G,expected in ((((1,0,0),(0,4,0),(0,0,9)),(1,4,9)),
                           (((5,6),(6,8)),(1,4)),
                           (((F(1,2),0),(0,F(3,2))),(F(1,2),F(3,2)))):
            L = Lattice("L",G)
            r = synthesize_lengths(L)
            self.assertEqual(r.check().squared_minima,expected)
            self.assert_reference(L,r)
            self.assertTrue(r.certificate.proof.check().exact)

    def test_nonsharp_control_and_ambient_fallback(self):
        L = Lattice("H",((2,1),(1,2)))
        r = synthesize_lengths(L)
        self.assert_reference(L,r)
        self.assertFalse(r.check().exact)
        self.assertGreater(r.certificate.proof.check().slack_factor,1)
        G = tuple(tuple((i+1)**2 if i==j else 0 for j in range(5)) for i in range(5))
        r = synthesize_lengths(Lattice("rank5",G),max_compound_rank=16)
        self.assertEqual(r.check().squared_minima,(1,4,9,16,25))
        s = synthesize_lengths(Lattice("rank5",G),max_compound_rank=1)
        self.assertTrue(s.verify())
        self.assertTrue(all(w.ambient for w in s.certificate.proof.forms))
        self.assertFalse(s.check().exact)

    def test_incidence_and_symbolic_cardinality(self):
        _,_,C = from_operator(lambda a,b:None)
        term = C("b")*C("X")+C("c")*C("Y")
        metric = lazy_lattice(term,rows=("a","b","c"),cardinalities={"X":3,"Y":8})
        r = synthesize_incidence_lengths(metric)
        self.assertTrue(r.verify(metric))
        self.assertEqual(r.result.check().squared_minima,(1,4,9))
        changed = lazy_lattice(term,rows=metric.rows,cardinalities={"X":4,"Y":8})
        self.assertFalse(r.verify(changed))
        self.assertFalse(replace(r,rows=("b","a","c")).verify(metric))
        pair = lazy_lattice(C("a","b")*C("X"),cardinalities={"X":1_000_000})
        s = synthesize_incidence_lengths(pair,rounds=2,slack_rounds=8)
        self.assertTrue(s.verify(pair))
        self.assertEqual(s.result.check().intervals[0].upper,2)
        self.assertEqual(pair.logical_destinations,1_000_000)
        # One frozen group, not a million expanded destinations.
        self.assertEqual(len(pair.groups),1)

    def test_primitive_and_rejection(self):
        c,P = _primitive(((F(2,3),F(0)),(F(0),F(4,3))))
        self.assertEqual((c,P),(F(3,2),((1,0),(0,2))))
        L = Lattice("L",identity_matrix(2))
        for kw in (dict(rounds=-1),dict(rounds=True),dict(slack_rounds=25),
                   dict(max_entries=3),dict(max_compound_rank=33),
                   dict(max_bits=0),dict(suggestions=((0,0),)),
                   dict(suggestions=((F(1,2),1),))):
            with self.assertRaises(ValueError): synthesize_lengths(L,**kw)
        with self.assertRaises(ValueError): synthesize_lengths(Lattice("rank1",((1,),)))


if __name__=="__main__":
    unittest.main()
