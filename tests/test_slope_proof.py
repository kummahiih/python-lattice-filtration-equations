import unittest
from lattice_filtration_equations.slope_proof import ScoreModel, orthogonal_model, exhaustive
from lattice_filtration_equations import canonical_filtration, context_equal


class SlopeProofTests(unittest.TestCase):
    def test_exact_orthogonal_control(self):
        m=orthogonal_model((3,1,1,-1))
        self.assertEqual(m.chain(),(0,1,7,15))
        self.assertTrue(m.verify())
        # Scale the metric by 64 to get integral squared lengths.
        stages=canonical_filtration([[v if i==j else 0 for j in range(4)]
                                     for i,v in enumerate((1,16,16,256))])
        self.assertEqual(tuple(s.rank for s in stages),(0,1,3,4))

    def test_orthogonal_model_accepts_one_shot_iterables(self):
        exponents = (d for d in (3, -1))
        self.assertEqual(orthogonal_model(exponents).degrees, (0, 3, -1, 2))

    def test_ties_and_residual_obstruction(self):
        m=ScoreModel((0,3,1,6))
        self.assertEqual(m.optimizers(3),(0,1,3))
        self.assertEqual(m.chain(),(0,3))
        self.assertTrue(m.verify())
        # At a higher threshold the empty high family member is
        # contained in every object, but not every quotient is low.
        h,l=m.cut(4)
        self.assertEqual(h,(0,))
        self.assertEqual(m.residual(h),(0,1,2,3))
        self.assertNotEqual(l,m.residual(h))

    def test_frozen_chain(self):
        m=orthogonal_model((3,2,1,0))
        a,b=m.chain_terms()
        self.assertTrue(context_equal(a,b))
        self.assertEqual(len(a.operations),10)
        self.assertEqual(len(b.operations),10)
        self.assertFalse(a.sources or a.sinks)

    def test_negative_degree(self):
        with self.assertRaises(ValueError):
            ScoreModel((0,2,2,1))

    def test_empty_frame(self):
        self.assertTrue(orthogonal_model(()).verify())

    def test_exhaustive(self):
        self.assertGreater(exhaustive(),0)
