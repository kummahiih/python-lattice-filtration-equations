import unittest
from dataclasses import replace
from itertools import product

from lattice_filtration_equations.overlap_deduction import solve_overlap, _pair_probe
from lattice_filtration_equations.overlap_examples import batch,check,disjoint,maximal,collective
from lattice_filtration_equations.masked_deduction import observe,full_gram_control
from lattice_filtration_equations.deduction_examples import _start
from lattice_filtration_equations.graph_completion import _edges


class OverlapTests(unittest.TestCase):
    def test_batch(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                check(ex)

    def test_disjoint_and_maximal(self):
        for ex in (disjoint(),maximal()):
            p = solve_overlap(ex.observation,ex.gram)
            self.assertTrue(p.verify())
            self.assertEqual(p.discovery.basis,())
            self.assertEqual(p.pair_certificate(0,1).pullback(),ex.gram)
            self.assertEqual(p.result.sinks,ex.observation.term.sinks)
            self.assertEqual(p.result.sources,ex.observation.term.sources)
            self.assertIs(p.result.operator,ex.observation.term.operator)
            self.assertIn(("rest","outside"),_edges(p.result))
        p = solve_overlap(maximal().observation,maximal().gram)
        self.assertIn("overlap-difference",p.steps[0].labels)
        self.assertEqual(p.steps[0].inference.bounds,(0,2))

    def test_relational_strict_prefix(self):
        ex = collective()
        bits = solve_overlap(ex.observation,ex.gram,overlap_mode="bits")
        rel = solve_overlap(ex.observation,ex.gram)
        self.assertTrue(rel.verify())
        self.assertEqual(bits.status,rel.status)
        self.assertEqual(rel.status,"stalled")
        self.assertNotIn(("e","y"),bits.known_after)
        self.assertEqual(rel.known_after["e","y"],0)
        self.assertEqual(rel.products_after["b","e","y"],0)
        self.assertTrue(any(s.inference.kind=="kernel" and
                            ("e","y",0) in s.inference.forced for s in rel.steps))
        self.assertIsNone(rel.result)
        self.assertFalse(replace(rel,pair_tests=0).verify())
        s = next(s for s in rel.steps if s.inference.products)
        bad = replace(s,inference=replace(s.inference,products=()))
        self.assertFalse(replace(rel,steps=tuple(bad if x is s else x for x in rel.steps)).verify())

    def test_zero_product_not_two_zeros(self):
        obs = observe(_start(()),tuple("ab"),("x",),())
        change,bounds = _pair_probe(obs,{}, {}, ("a","b"),0,True)
        self.assertEqual(bounds,(0,1))
        self.assertEqual(change,((),(("a","b","x",0),)))
        change,bounds = _pair_probe(obs,{}, {}, ("a","b"),1,True)
        self.assertEqual(change,((("a","x",1),("b","x",1)),(("a","b","x",1),)))
        # Isolate the upper-overlap formula with diagonals disabled.
        p = solve_overlap(obs,((2,1),(1,2)),diagonal=False,max_patterns=1)
        self.assertTrue(p.verify())
        self.assertEqual(p.status,"verified")
        self.assertEqual(p.steps[0].labels,("overlap-upper","overlap-upper"))

    def test_all_two_row_masks(self):
        # Exhaustive ternary observations of four incidences across
        # several independent realizable target Grams.
        rows,cols = tuple("ab"),tuple("xy")
        frame = tuple(product(rows,cols))
        grams = (((2,0),(0,2)),((2,1),(1,2)),((3,1),(1,2)))
        for states in product((None,0,1),repeat=4):
            observed = tuple(p for p,b in zip(frame,states) if b==1)
            known = {p for p,b in zip(frame,states) if b is not None}
            obs = observe(_start(observed),rows,cols,known)
            for g in grams:
                oracle = full_gram_control(obs,g)
                p = solve_overlap(obs,g)
                self.assertTrue(p.verify())
                if p.status=="verified":
                    self.assertEqual(oracle.count,1)
                    self.assertEqual(_edges(p.result),oracle.positives)
                elif p.status in ("infeasible","inconsistent_gram"):
                    self.assertEqual(oracle.count,0)
                else:
                    self.assertEqual(p.status,"stalled")
                    self.assertIsNone(p.result)


if __name__=="__main__":
    unittest.main()
