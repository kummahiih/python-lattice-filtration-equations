import unittest
from dataclasses import replace
from itertools import product

from category_equations import from_operator
from lattice_filtration_equations.compositional_deduction import (
    deduce, relation_block, eliminate_unknowns,
)
from lattice_filtration_equations.deduction_examples import (
    batch, full_adder, adder_gram, cyclic_system, contradiction, residual_chain,
    copy_chain, bounded_binary,
)
from lattice_filtration_equations.graph_completion import (
    complete_relations, complete_from_gram, framed_gram,
)
from lattice_filtration_equations.semantics import context_equal


class CompositionalDeductionTests(unittest.TestCase):
    def test_batch(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                result,control = ex.check()
                self.assertEqual(result.status,ex.expected_status)
                self.assertEqual(control.count,ex.expected_count)

    def test_adder_and_geometry(self):
        ex = full_adder()
        d,control = ex.check()
        self.assertEqual([s.rule for s in d.steps],["carry","carry","disjoint-union"])
        self.assertEqual([s.premise.weights for s in d.steps],[(0,0,1),(0,1,0),(1,0,0)])
        self.assertEqual(d.pattern_tests,112)
        self.assertEqual(control.pattern_tests,256)
        self.assertEqual(framed_gram(d.result,ex.rows,ex.columns),adder_gram())
        gd = complete_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,adder_gram())
        self.assertEqual(gd.status,"verified")
        self.assertTrue(context_equal(d.result,gd.result))
        block = relation_block(d)
        self.assertEqual(block.pullback(),((3,-2,-2),(-2,7,-1),(-2,-1,7)))
        self.assertTrue(block.is_isometric_embedding)
        # Sum the three premises with weights 2,1,1: a+b+c=p+2m.
        from lattice_filtration_equations.compositional_deduction import Premise
        total = Premise((1,1,1,0,0,-1,0,-2),(0,)*8,(2,1,1))
        self.assertTrue(total.follows_from(d.premises))
        self.assertEqual(sum(sum(total.coefficients[i]*int(e.source==u and e.sink==v)
                                 for i,u in enumerate(ex.rows) for e in d.result.operations)**2
                             for v in ex.columns),0)
        # Every step preserves both interfaces and unrelated frozen edges.
        for s in d.steps:
            self.assertEqual(s.result.sinks,ex.term.sinks)
            self.assertEqual(s.result.sources,ex.term.sources)
            self.assertIn(("rest","outside"),{(e.source,e.sink) for e in s.result.operations})

    def test_elimination_and_tampered_provenance(self):
        ex = cyclic_system()
        d,_ = ex.check()
        self.assertEqual(d.steps[0].premise.coefficients,( -1,1,-1,2,0,0))
        self.assertEqual(d.steps[0].premise.weights,(-1,1,-1))
        self.assertEqual(d.steps[0].rule,"signature")
        self.assertTrue(d.verify())
        bad_p = replace(d.steps[0].premise,weights=(0,0,1))
        bad = replace(d,steps=(replace(d.steps[0],premise=bad_p),)+d.steps[1:])
        self.assertFalse(bad.verify())
        local,_ = cyclic_system(eliminate=False).check()
        self.assertEqual(local.steps,())
        self.assertIsNone(local.result)

    def test_conflict_after_prefix(self):
        d,control = contradiction().check()
        self.assertEqual(len(d.steps),2)
        self.assertTrue(d.verify_prefix())
        self.assertTrue(d.verify_conflict())
        self.assertFalse(d.verify())
        self.assertIsNone(d.result)
        self.assertEqual(control.status,"infeasible")

    def test_residual_zero_and_explicit_new_columns(self):
        ex = residual_chain()
        d,_ = ex.check()
        self.assertEqual([s.inferred for s in d.steps],
                         [(("d",("y",)),),(("e",()),),(("f",("z",)),)])
        self.assertIn("e",d.steps[-1].known_before)
        self.assertTrue(relation_block(d,3).is_isometric_embedding)
        self.assertNotIn("z",d.result.sources)
        self.assertIn(("f","z"),{(e.source,e.sink) for e in d.result.operations})

    def test_width_budget_and_long_chain(self):
        ex = copy_chain()
        d,c = ex.check()
        self.assertEqual(len(d.steps),10)
        self.assertEqual(d.pattern_tests,60)
        self.assertEqual(c.pattern_tests,3072)
        with self.assertRaises(ValueError):
            complete_relations(ex.term,ex.rows,ex.columns,ex.unknown,ex.relations)
        ex = bounded_binary()
        d,_ = ex.check()
        self.assertEqual(d.status,"stalled")
        solved = deduce(ex.term,ex.rows,ex.columns,ex.unknown,ex.relations,max_local_unknown=3)
        self.assertTrue(solved.verify())

    def test_elimination_preserves_residual_provenance(self):
        I,O,C = from_operator(lambda a,b: None)
        term = C("a")*C("x")
        rows,cols = ("a","d","e"),("x","y")
        # First equation is ambiguous at x, second at y; elimination
        # gives d=x and e empty. The nonzero RHS is carried.
        rel = ((1,-1,-1),(0,1,-1))
        residuals = ((0,0),(1,0))
        local = deduce(term,rows,cols,("d","e"),rel,residuals=residuals,eliminate=False)
        self.assertEqual(local.status,"stalled")
        d = deduce(term,rows,cols,("d","e"),rel,residuals=residuals)
        self.assertTrue(d.verify())
        self.assertEqual(d.steps[0].premise.weights,(-1,1))
        self.assertEqual(d.steps[0].premise.residual,(1,0))
        for p in eliminate_unknowns(d.premises,(1,2)):
            self.assertTrue(p.follows_from(d.premises))
        self.assertTrue(relation_block(d).is_isometric_embedding)

    def test_literal_and_empty_frame(self):
        I,O,C = from_operator(lambda a,b: None)
        for t in (I,O):
            with self.assertRaises(ValueError):
                deduce(t,("a","d"),("x",),("d",),((1,-1),))
        d = deduce(C(I),("a","d"),(),("d",),((1,-1),))
        self.assertTrue(d.verify())
        self.assertTrue(context_equal(d.result,C(I)))
        self.assertEqual(d.steps[0].inferred,(("d",()),))

    def test_exhaustive_small_cycles(self):
        I,O,C = from_operator(lambda a,b: None)
        # Every observed single-column signature, including the
        # fractional 111 case, checked against simultaneous enumeration.
        for bits in product((0,1),repeat=3):
            t = C(I)
            for u,b in zip("abc",bits):
                if b:
                    t = t+C(u)*C("x")
            rows = tuple("abcdef")
            rel = ((1,0,0,-1,-1,0),(0,1,0,0,-1,-1),(0,0,1,-1,0,-1))
            d = deduce(t,rows,("x",),rows[3:],rel)
            c = complete_relations(t,rows,("x",),rows[3:],rel)
            self.assertEqual(d.status,c.status)
            if c.status=="unique":
                self.assertTrue(d.verify())
                self.assertTrue(context_equal(d.result,c.result))
            else:
                self.assertTrue(d.verify_conflict())


if __name__=="__main__":
    unittest.main()
