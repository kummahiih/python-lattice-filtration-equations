import unittest
from itertools import product

from lattice_filtration_equations.formula_examples import (
    signed_examples,compare_signed,compare_gram,cycle_rollouts,
)
from lattice_filtration_equations.adaptive_examples import competing_formulas, batch
from lattice_filtration_equations.compositional_deduction import deduce, expression_cost
from lattice_filtration_equations.deduction_examples import _start
from lattice_filtration_equations.semantics import context_equal


class FormulaSynthesisTests(unittest.TestCase):
    def test_signed_batch(self):
        for ex in signed_examples():
            with self.subTest(example=ex[0]):
                old,new,_ = compare_signed(ex)
                if ex[0]=="invalid-nesting":
                    self.assertEqual(new.status,"infeasible")
                    self.assertEqual(new.formula_pairs,0)
                else:
                    self.assertEqual(new.status,"unique")
                    self.assertGreater(new.formula_pairs,0)
                    self.assertLessEqual(expression_cost(new.result),expression_cost(old.result))
                    self.assertEqual(new.result.sinks,ex[1].sinks)
                    self.assertEqual(new.result.sources,ex[1].sources)
                    self.assertIs(new.result.operator,ex[1].operator)

    def test_competing_formulas(self):
        old,new = compare_gram(competing_formulas())
        self.assertEqual(old.deduction.steps[0].rule,"signature")
        self.assertLess(expression_cost(new.result),expression_cost(old.result))
        self.assertEqual(old.deduction.pattern_tests,new.deduction.pattern_tests)

    def test_all_binary_difference_columns(self):
        for a,b in product((0,1),repeat=2):
            t = _start((("a","x" if a else ""),("b","x" if b else "")),boundary=True)
            result = deduce(t,tuple("abd"),("x",),("d",),((1,-1,-1),),
                            eliminate=False,compact=True)
            if b>a:
                self.assertTrue(result.verify_conflict())
            else:
                self.assertTrue(result.verify())
                self.assertEqual(result.steps[0].inferred,
                                 (("d",("x",) if a-b else ()),))
    def test_residuals_all_bits(self):
        for a,r in product((0,1),(-1,0,1)):
            t = _start((("a","x" if a else ""),))
            result = deduce(t,tuple("ad"),("x",),("d",),((-1,1),),
                            residuals=((r,),),compact=True)
            if a+r in (0,1):
                self.assertTrue(result.verify())
                self.assertEqual(result.steps[0].inferred,
                                 (("d",("x",) if a+r else ()),))
            else:
                self.assertTrue(result.verify_conflict())

    def test_gram_controls(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                old,new = compare_gram(ex)
                self.assertEqual(old.status,new.status)
                if old.deduction:
                    self.assertEqual(old.deduction.pattern_tests,new.deduction.pattern_tests)
                if old.result is not None:
                    self.assertTrue(context_equal(old.result,new.result))

    def test_rollout(self):
        for compact in (False,True):
            fixed,greedy,best,branches = cycle_rollouts(compact=compact)
            self.assertEqual(len(branches),8)
            self.assertTrue(best.verify())
            self.assertLessEqual(expression_cost(best.result),expression_cost(fixed.result))
            self.assertTrue(context_equal(best.result,greedy.result))
        with self.assertRaises(ValueError):
            cycle_rollouts(0)


if __name__=="__main__":
    unittest.main()
