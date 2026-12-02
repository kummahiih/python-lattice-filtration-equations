import unittest
from fractions import Fraction as F
from lattice_filtration_equations import context_equal, expression_cost, saturate, canonical_filtration
from lattice_filtration_equations.coupled_examples import (
    certify_flag, units, block_gram, coupled_rank_four, uncoupled_rank_four,
    coupled_rank_six, reverse_dual_flag, coupled_diagram, six_block_orders,
)
from lattice_filtration_equations.dual_examples import determinant


class CoupledExamplesTests(unittest.TestCase):
    def test_strong_coupling_creates_mixed_stage(self):
        coordinate,mixed=coupled_rank_four()
        self.assertEqual(coordinate.gram,((8,4,6,3),(4,8,3,6),
                                          (6,3,8,4),(3,6,4,8)))
        self.assertEqual([q.det_squared for q in coordinate.quotients],[48,F(147,16)])
        self.assertEqual([q.det_squared for q in mixed.quotients],[12,F(147,4)])
        self.assertTrue(all(q.semistable for q in coordinate.quotients+mixed.quotients))
        self.assertFalse(coordinate.canonical)
        self.assertTrue(mixed.canonical)
        self.assertEqual(mixed.cumulative_det_squared,(1,12,441))
        self.assertEqual(abs(determinant(mixed.basis)),1)
        self.assertEqual(mixed.quotients[1].gram,((7,F(7,2)),(F(7,2),7)))
        self.assertEqual(coordinate.quotients[0].gram,uncoupled_rank_four().quotients[0].gram)
        with self.assertRaises(NotImplementedError):
            canonical_filtration(tuple(tuple(int(x) for x in row) for row in mixed.gram))

    def test_equal_slopes_without_coupling(self):
        f=uncoupled_rank_four()
        self.assertTrue(all(q.semistable for q in f.quotients))
        self.assertEqual([q.det_squared for q in f.quotients],[48,48])
        self.assertFalse(f.increasing)
        self.assertFalse(f.canonical)  # supplied flag splits the equal-slope block

    def test_rank_six_and_dual(self):
        f=coupled_rank_six()
        self.assertTrue(f.canonical)
        self.assertEqual([q.det_squared for q in f.quotients],[12,F(243,4),243])
        self.assertEqual(f.cumulative_det_squared,(1,12,729,177147))
        self.assertEqual(f.quotients[1].gram,((9,F(9,2)),(F(9,2),9)))
        self.assertEqual(f.quotients[2].gram,((18,9),(9,18)))
        d=reverse_dual_flag(f)
        self.assertTrue(d.canonical)
        self.assertEqual([q.det_squared for q in d.quotients],[F(1,243),F(4,243),F(1,12)])
        self.assertEqual(d.cumulative_det_squared[-1]*f.cumulative_det_squared[-1],1)
        orders=six_block_orders()
        self.assertEqual(len(orders),6)
        self.assertEqual([order for order,flag in orders if flag.canonical],[(0,1,2)])

    def test_diagram_selection_and_modes(self):
        d=coupled_diagram()
        self.assertTrue(d.verify())
        self.assertEqual(expression_cost(d.compact),9)
        self.assertEqual(expression_cost(d.canonical_chain),5)
        for t,human in ((d.expanded,d.compact),(d.selected,d.canonical_chain)):
            for mode in ("plain","intersection","lattice"):
                r=saturate(t,mode=mode,max_rounds=3,max_nodes=1000)
                self.assertTrue(r.verify())
                self.assertTrue(context_equal(r.expression,human))
                self.assertLessEqual(r.cost,r.original_cost)

    def test_certificate_rejects_bad_inputs(self):
        with self.assertRaises(ValueError):
            certify_flag(((2,1),(1,2)),((2,0),(0,1)),(0,1,2))
        with self.assertRaises(ValueError):
            certify_flag(((1,2),(2,1)),units(2),(0,2))
        with self.assertRaises(ValueError):
            certify_flag(((1,0),(1,1)),units(2),(0,2))
        with self.assertRaises(ValueError):
            certify_flag(block_gram(((2,1),(1,2))),units(4),(0,4))
        with self.assertRaises(ValueError):
            certify_flag(((1,0),(0,1)),units(2),(0,1,1,2))

    def test_semistability_is_necessary(self):
        f=certify_flag(((1,0,0),(0,4,0),(0,0,25)),units(3),(0,2,3))
        self.assertTrue(f.increasing)
        self.assertFalse(f.quotients[0].semistable)
        self.assertFalse(f.canonical)


if __name__=="__main__":
    unittest.main()
