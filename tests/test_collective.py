import unittest
from fractions import Fraction as F
from itertools import product
from category_equations import Equal
from lattice_filtration_equations import context_equal,saturate
from lattice_filtration_equations.coupled_examples import block_gram,reverse_dual_flag,units
from lattice_filtration_equations.discovery import discover_block_flag
from lattice_filtration_equations.collective import (
    COLLECTIVE_K,UNPAIRED_G,relation_metric,collective_example,
    discover_unpaired_flag,collective_selection,select_branches,
)
from lattice_filtration_equations.dual_examples import determinant


class CollectiveTests(unittest.TestCase):
    def test_triple_relation_is_essential(self):
        pairwise,r,m=collective_example()
        self.assertFalse(pairwise.found)
        self.assertEqual(pairwise.stop_reason,"no_certificate")
        self.assertTrue(r.found and r.certificate.canonical)
        self.assertEqual(r.steps[0].combination,(1,1,1))
        self.assertEqual(m.generators,((1,0,1,0,1,0),(0,1,0,1,0,1)))
        self.assertEqual(r.steps[0].generators,m.generators)
        self.assertEqual(m.diagonal,((62,31),(31,62)))
        self.assertEqual(m.cross,((-60,-30),(-30,-60)))
        self.assertEqual(m.gram,((2,1),(1,2)))
        self.assertEqual([q.det_squared for q in r.certificate.quotients],
                         [3,48,F(4563,16)])
        self.assertTrue(reverse_dual_flag(r.certificate).canonical)

    def test_metric_expansion_signed_and_nonmatching_cross_blocks(self):
        g=((7,1,2,0),(1,6,1,-1),(2,1,8,2),(0,-1,2,9))
        for c in product(range(-2,3),repeat=2):
            if any(c):
                m=relation_metric(g,c,block_size=2)
                self.assertEqual(m.gram,tuple(tuple(m.diagonal[i][j]+m.cross[i][j]
                                                   for j in range(2)) for i in range(2)))
        with self.assertRaises(ValueError):
            relation_metric(g,(0,0),block_size=2)
        with self.assertRaises(ValueError):
            discover_block_flag(g,max_support=0)

    def test_unpaired_rank_three_mixed_widths(self):
        baseline=discover_unpaired_flag(UNPAIRED_G,max_support=2)
        self.assertFalse(baseline.found)
        r=discover_unpaired_flag(UNPAIRED_G,max_support=3)
        self.assertTrue(r.found and r.certificate.canonical)
        self.assertEqual(r.certificate.ranks,(0,1,3))
        self.assertEqual(r.steps[0].generators,((1,1,1),))
        self.assertEqual([q.det_squared for q in r.certificate.quotients],[1,12])
        self.assertEqual(abs(determinant(r.certificate.basis)),1)
        self.assertTrue(reverse_dual_flag(r.certificate).canonical)
        self.assertFalse(discover_unpaired_flag(UNPAIRED_G,widths=(1,)).found)
        # Permute individual coordinates; no paired ordering is supplied.
        order=(2,0,1)
        g=tuple(tuple(UNPAIRED_G[i][j] for j in order) for i in order)
        q=discover_unpaired_flag(g)
        self.assertTrue(q.found)
        self.assertEqual(q.certificate.ranks,(0,1,3))
        self.assertEqual([s.det_squared for s in q.certificate.quotients],[1,12])

    def test_unpaired_budget_and_invalid_inputs(self):
        for budget in (0,1,2):
            r=discover_unpaired_flag(UNPAIRED_G,max_candidates=budget)
            self.assertFalse(r.found)
            self.assertEqual(r.stop_reason,"candidate_budget")
            self.assertLessEqual(r.examined,budget)
        for g in (((1,2),(2,1)),((1,0),(1,1))):
            with self.assertRaises(ValueError):
                discover_unpaired_flag(g)
        with self.assertRaises(ValueError):
            discover_unpaired_flag(UNPAIRED_G,widths=(3,))
        with self.assertRaises(ValueError):
            discover_unpaired_flag(UNPAIRED_G,max_support=0)
        self.assertFalse(discover_unpaired_flag(units(3)).found)

    def test_reusable_symbolic_selection(self):
        candidates,s=collective_selection()
        self.assertEqual(len(candidates),13)
        self.assertEqual(s.accepted,("W+++",))
        self.assertTrue(s.verify())
        self.assertEqual(s.target.sinks,{"Z"})
        self.assertEqual(s.target.sources,{"L"})
        self.assertEqual({(e.source,e.sink) for e in s.target.operations},
                         {("Z","W+++"),("W+++","L")})
        self.assertTrue(context_equal(Equal.factor_diagram(s.selection,s.I,s.O,s.C),s.target))
        for mode in ("plain","intersection","lattice"):
            r=saturate(s.selection,mode=mode,max_rounds=2,max_nodes=1000,structural=True)
            self.assertTrue(r.verify())
            self.assertEqual(r.cost,5)
            self.assertTrue(context_equal(r.expression,s.target))
        for keep in (("a",),("a","c"),("a","b","c")):
            self.assertTrue(select_branches(("a","b","c"),keep).verify())
        with self.assertRaises(ValueError):
            select_branches(("a","b"),("c",))


if __name__=="__main__":
    unittest.main()
