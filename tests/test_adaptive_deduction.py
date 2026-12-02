import unittest

from lattice_filtration_equations.adaptive_examples import batch, compare, metrics, competing_formulas, nonempty_stall
from lattice_filtration_equations.compositional_deduction import deduce, expression_cost
from lattice_filtration_equations.deduction_examples import contradiction, full_adder
from lattice_filtration_equations.kernel_examples import adder
from lattice_filtration_equations.semantics import context_equal


class AdaptiveDeductionTests(unittest.TestCase):
    def test_matched_controls(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                programs,control = compare(ex)
                adaptive = programs[3]
                if ex.name in ("adder","permuted-adder","cycle","four-input","competing-formulas"):
                    self.assertEqual(adaptive.status,"verified")
                elif ex.name in ("no-kernel","nonempty-stall"):
                    self.assertEqual(adaptive.status,"stalled")
                elif ex.name=="fractional":
                    self.assertEqual(adaptive.status,"infeasible")
                elif ex.name=="same-kernel-wrong-gram":
                    self.assertEqual(adaptive.status,"inconsistent_gram")
                else:
                    self.assertEqual(adaptive.status,"inconsistent_known_block")
                self.assertEqual(programs[2].selected,adaptive.selected)

    def test_preserve_boundary_and_provenance(self):
        ex = adder(permuted=True)
        p = ex.solve("adaptive")
        self.assertTrue(p.deduction.verify())
        self.assertEqual(p.result.sources,ex.term.sources)
        self.assertEqual(p.result.sinks,ex.term.sinks)
        self.assertIs(p.result.operator,ex.term.operator)
        for step in p.deduction.steps:
            self.assertTrue(step.premise.follows_from(p.deduction.premises))
        self.assertTrue(context_equal(p.result,ex.solve("pool").result))
        self.assertGreater(metrics(p)[4],0)

    def test_competing_formulas(self):
        programs,_ = compare(competing_formulas())
        fixed,adaptive = programs[2:4]
        self.assertEqual(fixed.deduction.steps[0].rule,"signature")
        self.assertEqual(adaptive.deduction.steps[0].rule,"disjoint-union")
        self.assertLess(metrics(adaptive)[-1],metrics(fixed)[-1])
        self.assertTrue(context_equal(fixed.result,adaptive.result))

    def test_stalled_nonempty_kernel(self):
        programs,control = compare(nonempty_stall())
        self.assertTrue(programs[3].discovery.basis)
        self.assertEqual(programs[3].status,"stalled")
        self.assertEqual(control.status,"underdetermined_by_kernel")
        self.assertIsNone(programs[3].result)

    def test_conflict_and_cost(self):
        ex = contradiction()
        d = deduce(ex.term,ex.rows,ex.columns,ex.unknown,ex.relations,
                   adaptive=True,eliminate=False)
        self.assertEqual(d.status,"infeasible")
        self.assertTrue(d.verify_conflict())
        self.assertIsNone(d.result)
        ex = full_adder()
        d = ex.solve()
        self.assertEqual(sorted(expression_cost(s) for _,s in d.steps[0].stars),[20,27])
        self.assertGreater(expression_cost(d.result),expression_cost(ex.term))


if __name__=="__main__":
    unittest.main()
