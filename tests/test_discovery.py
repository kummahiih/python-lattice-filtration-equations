import unittest
from fractions import Fraction as F
from category_equations import EquationMap, simplify
from lattice_filtration_equations import context_equal,saturate
from lattice_filtration_equations.coupled_examples import block_gram,coupled_diagram,reverse_dual_flag
from lattice_filtration_equations.discovery import discover_block_flag,discovered_diagram


class DiscoveryTests(unittest.TestCase):
    def test_find_mixed_stage_without_supplied_basis(self):
        for coupling,sign in ((3,-1),(-3,1)):
            g=block_gram(((4,coupling),(coupling,4)))
            r,chain=discovered_diagram(g)
            self.assertTrue(r.found)
            self.assertTrue(r.certificate.canonical)
            self.assertEqual(r.steps[0].combination,(1,sign))
            self.assertEqual(r.steps[0].generators,((1,0,sign,0),(0,1,0,sign)))
            self.assertEqual([q.det_squared for q in r.certificate.quotients],
                             [12,F(147,4)])
            self.assertEqual(str(chain),"C(L0) * C(L2) * C(L4)")
            self.assertTrue(reverse_dual_flag(r.certificate).canonical)

    def test_three_blocks_and_permuted_order(self):
        k=((2,1,1),(1,5,2),(1,2,10))
        for order in ((0,1,2),(2,0,1),(1,2,0)):
            g=block_gram(tuple(tuple(k[i][j] for j in order) for i in order))
            r=discover_block_flag(g)
            self.assertTrue(r.found)
            self.assertTrue(r.certificate.canonical)
            self.assertEqual([q.det_squared for q in r.certificate.quotients],
                             [12,F(243,4),243])

    def test_inconclusive_and_budget(self):
        g=block_gram(((4,0),(0,4)))
        r,chain=discovered_diagram(g)
        self.assertFalse(r.found)
        self.assertIsNone(chain)
        self.assertEqual(r.stop_reason,"no_certificate")
        for budget in (0,1,2):
            r=discover_block_flag(block_gram(((4,3),(3,4))),budget)
            self.assertFalse(r.found)
            self.assertLessEqual(r.examined,budget)
            self.assertEqual(r.stop_reason,"candidate_budget")
        with self.assertRaises(ValueError):
            discover_block_flag(((1,),))
        with self.assertRaises(ValueError):
            discover_block_flag(((1,2),(2,1)))

    def test_tuned_solver_reaches_human_forms(self):
        d=coupled_diagram()
        m=EquationMap(d.I,d.O,d.C,structural=True)
        result,path=simplify(d.selected,1,m)
        self.assertTrue(context_equal(result,d.canonical_chain))
        self.assertEqual(len(path),2)
        self.assertEqual(str(result),str(d.canonical_chain))
        for mode in ("plain","intersection","lattice"):
            for t,target,cost in ((d.expanded,d.compact,9),(d.selected,d.canonical_chain,5)):
                r=saturate(t,mode=mode,max_rounds=3,max_nodes=1000,structural=True)
                self.assertTrue(r.verify())
                self.assertTrue(context_equal(r.expression,target))
                self.assertEqual(r.cost,cost)
                self.assertTrue(any(w.rule=="structural-diagram" for w in r.witnesses))


if __name__=="__main__":
    unittest.main()
