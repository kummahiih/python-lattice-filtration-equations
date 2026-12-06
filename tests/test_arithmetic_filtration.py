import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product

from lattice_filtration_equations.arithmetic_filtration import (
    arithmetic_filtration, worked_example,
)
from lattice_filtration_equations.level_geometry import LevelStructure


class ArithmeticFiltrationTests(unittest.TestCase):
    def test_indices_quotients_and_slopes(self):
        c = worked_example()
        self.assertEqual(c.indices, (1, 2, 4, 20))
        self.assertEqual(c.step_indices, (2, 2, 5))
        self.assertEqual(tuple(s.lattice.det_squared for s in c.stages),
                         (1, 4, 16, 400))
        self.assertEqual(tuple(tuple(t.rank for t in s.canonical) for s in c.stages),
                         ((0, 2), (0, 1, 2), (0, 2), (0, 2)))
        self.assertEqual(c.stages[1].slope_profile, ((1, F(1)), (1, F(4))))
        self.assertEqual(c.stages[-1].slope_profile, ((2, F(400)),))
        self.assertEqual(tuple(s.ledger.valuations for s in c.steps),
                         (((2, 1),), ((2, 1),), ((5, 1),)))
        self.assertTrue(c.verify())
        d, term = c.diagram()
        self.assertTrue(d.check_term(term))
        self.assertEqual(term.sinks, {"K3"})
        self.assertEqual(term.sources, {"K0"})
        self.assertEqual(d.path("K3", "K2", "K1", "K0").matrix,
                         c.stages[-1].level.kernel)

    def test_order_changes_prefix_but_not_final_level(self):
        c = worked_example()
        for order in permutations(c.constraints):
            w = arithmetic_filtration(c.model, order)
            self.assertEqual(w.stages[-1].level, c.stages[-1].level)
            self.assertEqual(w.stages[-1].slope_profile, c.stages[-1].slope_profile)
            self.assertTrue(w.verify())
        r = arithmetic_filtration(c.model, tuple(reversed(c.constraints)))
        self.assertEqual(r.indices, (1, 5, 10, 20))
        self.assertNotEqual(c.stages[1].level, r.stages[1].level)

    def test_direct_residue_reference_and_quotient_projection(self):
        c = worked_example()
        counts = [0]*4
        for x,y in product(range(10), repeat=2):
            expected = (True, y%2==0, x%2==y%2==0,
                        x%2==y%2==0 and (x-3*y)%5==0)
            for i, stage in enumerate(c.stages):
                self.assertEqual(stage.level.label((x,y)) == (0,0), expected[i])
                counts[i] += expected[i]
                for j in range(i+1):
                    self.assertEqual(c.label_projection(i,j,(x,y)),
                                     c.stages[j].level.label((x,y)))
        self.assertEqual(tuple(100//n for n in counts), c.indices)

    def test_redundant_empty_and_invalid(self):
        c = worked_example()
        w = arithmetic_filtration(c.model, ((2,"X"), (2,"X"), (3,"X"), (5,"I")))
        self.assertEqual(w.indices, (1,2,2,2,2))
        self.assertTrue(w.verify())
        z = arithmetic_filtration(c.model, ())
        self.assertEqual(z.indices, (1,))
        self.assertTrue(z.verify())
        with self.assertRaises(ValueError):
            z.diagram()
        for p,name in ((4,"X"), (True,"X"), (2,"unknown")):
            with self.assertRaises(ValueError):
                arithmetic_filtration(c.model, ((p,name),))
        with self.assertRaises(ValueError):
            c.label_projection(0,1,(0,0))

    def test_forged_same_index_and_quotient(self):
        c = worked_example()
        wrong = LevelStructure(c.stages[1].level.lattice, ((2,0),(0,1)))
        stage = replace(c.stages[1], deformation=replace(
            c.stages[1].deformation, level=wrong))
        self.assertFalse(replace(c, stages=(c.stages[0],stage,*c.stages[2:])).verify())
        bad = replace(c.steps[0], quotient=LevelStructure(
            c.steps[0].quotient.lattice, ((1,0),(0,1))))
        self.assertFalse(replace(c, steps=(bad,*c.steps[1:])).verify())

    def test_replay_rejects_forged_canonical_stage(self):
        c=worked_example()
        self.assertTrue(c.verify())
        stage=c.stages[1]
        a=stage.canonical[1]
        bad=replace(a,quotient_rank=True)
        changed=replace(stage,canonical=(stage.canonical[0],bad,*stage.canonical[2:]))
        self.assertFalse(replace(c,stages=(c.stages[0],changed,*c.stages[2:])).verify())


if __name__ == "__main__":
    unittest.main()
