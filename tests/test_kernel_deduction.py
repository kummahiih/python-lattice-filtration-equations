import unittest
from dataclasses import replace
from itertools import product

from category_equations import from_operator
from lattice_filtration_equations.kernel_deduction import discover_kernel, program_from_gram
from lattice_filtration_equations.kernel_examples import (
    batch, adder, cycle, copies, no_kernel, wrong_metric,
)
from lattice_filtration_equations.semantics import context_equal


class KernelDeductionTests(unittest.TestCase):
    def test_batch(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                ex.check()

    def test_adder_recovers_compositional_relations(self):
        ex = adder()
        raw,sparse,control = ex.check()
        self.assertEqual(raw.discovery.basis,(
            (1,1,0,-1,-2,0,0,0),(0,0,1,1,0,-1,-2,0),(1,1,1,0,0,-1,0,-2)))
        self.assertEqual(tuple(v.coefficients for v in sparse.selected),(
            (0,0,0,0,1,0,1,-1),(0,0,1,1,0,-1,-2,0),(1,1,0,-1,-2,0,0,0)))
        v = sparse.selected[0]
        self.assertEqual(v.norm,3)
        self.assertEqual(v.weights, (1,1,-1))
        self.assertEqual(v.divisor,-2)
        self.assertEqual([s.rule for s in raw.deduction.steps],["carry","carry","signature"])
        self.assertEqual([s.rule for s in sparse.deduction.steps],["carry","carry","disjoint-union"])
        self.assertTrue(context_equal(raw.result,sparse.result))
        self.assertEqual(sparse.metric_certificate().pullback(),((3,-2,-2),(-2,7,-1),(-2,-1,7)))
        self.assertEqual(sparse.discovery.examined,56)
        self.assertTrue(sparse.discovery.exhausted)
        self.assertEqual(control.completion.pattern_tests,256)

    def test_permutation_and_radius(self):
        ex = adder(permuted=True)
        raw,sparse,_ = ex.check()
        self.assertEqual(raw.deduction.steps,())
        self.assertEqual([s.rule for s in sparse.deduction.steps],["carry","carry","disjoint-union"])
        self.assertEqual({u:ns for step in sparse.deduction.steps for u,ns in step.inferred}["m"],
                         ("011","101","110","111"))
        narrow = ex.solve(radius=1)
        self.assertEqual(narrow.status,"verified")
        self.assertNotEqual([s.rule for s in narrow.deduction.steps],
                            ["carry","carry","disjoint-union"])
        self.assertTrue(context_equal(narrow.result,sparse.result))
        zero = ex.solve(max_combinations=0)
        self.assertEqual(zero.status,"stalled")
        self.assertFalse(zero.discovery.exhausted)
        self.assertEqual(zero.discovery.examined,0)

    def test_budget_and_basis_provenance(self):
        ex = adder()
        g = discover_kernel(ex.gram,max_combinations=1)
        self.assertEqual(g.examined,1)
        self.assertFalse(g.exhausted)
        self.assertTrue(g.verify())
        full = discover_kernel(ex.gram)
        v = full.sparse[0]
        bad = replace(v,divisor=1)
        self.assertFalse(bad.verify(full.basis,full.gram,1))
        self.assertFalse(replace(full,sparse=(bad,)+full.sparse[1:]).verify())
        self.assertTrue(copies().solve().verify())

    def test_cycle_negative_control(self):
        ex = cycle()
        raw,sparse,control = ex.check()
        self.assertEqual(raw.status,"verified")
        self.assertEqual(sparse.status,"stalled")
        self.assertEqual(control.status,"verified")
        fixed = ex.solve(eliminate=True)
        self.assertEqual(fixed.status,"verified")
        self.assertTrue(context_equal(fixed.result,raw.result))

    def test_overcomplete_pool_control(self):
        for ex in (adder(),adder(permuted=True),cycle()):
            raw,sparse,control = ex.check()
            pool = ex.solve("pool")
            self.assertEqual(pool.status,"verified")
            self.assertTrue(pool.verify())
            self.assertGreater(len(pool.selected),len(pool.metric_basis))
            self.assertTrue(context_equal(pool.result,control.result))
            self.assertEqual(pool.metric_certificate().pullback(),
                             tuple(tuple(sum(x*y for x,y in zip(a.coefficients,b.coefficients))
                                         for b in pool.metric_basis) for a in pool.metric_basis))
            self.assertTrue(pool.metric_certificate().is_isometric_embedding)
        ex = wrong_metric()
        bad = ex.solve("pool")
        self.assertEqual(bad.status,"inconsistent_gram")
        self.assertIsNone(bad.result)

    def test_wrong_metric_and_no_kernel(self):
        _,bad,_ = wrong_metric().check()
        self.assertTrue(bad.deduction.verify())
        self.assertIsNone(bad.result)
        with self.assertRaises(ValueError):
            bad.metric_certificate()
        d = no_kernel().solve()
        self.assertEqual(d.discovery.basis,())
        self.assertEqual(d.discovery.examined,0)
        self.assertTrue(d.verify())
        self.assertFalse(replace(d,status="verified").verify())

    def test_regularizer_and_validation(self):
        ex = adder()
        r = 5
        g = tuple(tuple(x+(r-1)*int(i==j) for j,x in enumerate(row))
                  for i,row in enumerate(ex.gram))
        d = program_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,g,r)
        self.assertEqual(d.status,"verified")
        self.assertEqual(d.metric_certificate().pullback()[0][0],15)
        for invalid in (((1,2),(0,1)),((1,2),(2,1)),((1.0,),),()):
            with self.assertRaises(ValueError):
                discover_kernel(invalid)
        for opts in (dict(radius=0),dict(max_combinations=-1),dict(radius=True)):
            with self.assertRaises(ValueError):
                discover_kernel(ex.gram,**opts)
        I,O,C = from_operator(lambda a,b: None)
        with self.assertRaises(ValueError):
            program_from_gram(I,("a","b"),("x",),("b",),((2,1),(1,2)))

    def test_all_two_bit_observations(self):
        # The target metric is specified by the counts of each observed
        # input signature, including an empty signature. The solver gets
        # neither the carry rule nor the missing rows.
        I,O,C = from_operator(lambda a,b: None)
        for a,b in product((0,1),repeat=2):
            t = C(I)
            if a:
                t = t+C("a")*C("x")
            if b:
                t = t+C("b")*C("x")
            v = (a,b,a^b,a&b)
            g = tuple(tuple(x*y+int(i==j) for j,y in enumerate(v)) for i,x in enumerate(v))
            d = program_from_gram(t,tuple("abde"),("x",),("d","e"),g,eliminate=True)
            self.assertEqual(d.status,"verified")
            self.assertTrue(d.verify())
            self.assertEqual({(e.source,e.sink) for e in d.result.operations if e.source in ("d","e")},
                             {(u,"x") for u,b in zip(("d","e"),v[2:]) if b})


if __name__=="__main__":
    unittest.main()
