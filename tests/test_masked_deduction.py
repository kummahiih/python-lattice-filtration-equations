import unittest
from dataclasses import replace
from itertools import product

from lattice_filtration_equations.masked_deduction import (
    observe,solve_masked,kernel_control,full_gram_control,
)
from lattice_filtration_equations.masked_examples import split,batch,check,weighted_consensus
from lattice_filtration_equations.deduction_examples import _start
from lattice_filtration_equations.graph_completion import _edges
from lattice_filtration_equations.semantics import context_equal


class MaskedDeductionTests(unittest.TestCase):
    def test_batch(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                p,k,f = check(ex)
                self.assertEqual(p.status,ex.expected)

    def test_partial_bits_and_diagonal(self):
        ex = split(1)
        p,k,f = check(ex)
        self.assertEqual(k.count,2)
        self.assertEqual(f.count,1)
        self.assertEqual([s.kind for s in p.steps],["kernel","diagonal","kernel"])
        self.assertEqual(p.steps[0].forced,(("e","x",0),))
        self.assertEqual(p.steps[1].forced,(("d","y",0),))
        self.assertEqual(p.steps[2].forced,(("e","y",1),))
        self.assertEqual(p.steps[-1].labels,("masked-difference",))
        self.assertEqual(p.metric_certificate().pullback(),((3,),))
        self.assertEqual(p.result.sinks,ex.observation.term.sinks)
        self.assertEqual(p.result.sources,ex.observation.term.sources)
        self.assertIs(p.result.operator,ex.observation.term.operator)
        self.assertIn(("rest","outside"),_edges(p.result))
        old = solve_masked(ex.observation,ex.gram,diagonal=False)
        self.assertEqual(old.status,"stalled")
        self.assertIsNone(old.result)
        self.assertEqual(old.known_after["e","x"],0)
        self.assertNotIn(("e","y"),old.known_after)
        self.assertFalse(replace(p,pattern_tests=0).verify())
        self.assertFalse(replace(p,steps=(replace(p.steps[0],forced=(("e","x",1),)),)+p.steps[1:]).verify())

    def test_negative_not_unknown(self):
        a,b = split(0),split()
        self.assertEqual(_edges(a.observation.term),_edges(b.observation.term))
        self.assertEqual(a.observation.initial()["d","x"],0)
        self.assertNotIn(("d","x"),b.observation.initial())
        p,_,_ = check(a)
        self.assertEqual(p.known_after["d","y"],1)
        self.assertEqual(p.known_after["e","x"],1)

    def test_consensus_without_unique_column(self):
        ex = split(zero_column=True)
        p,k,f = check(ex)
        self.assertEqual(p.status,"stalled")
        self.assertEqual(p.known_after["d","z"],0)
        self.assertEqual(p.known_after["e","z"],0)
        self.assertNotIn(("d","x"),p.known_after)
        self.assertEqual(k.count,4)
        self.assertEqual(f.count,2)

    def test_weighted_consensus_in_ambiguous_column(self):
        p,k,f = check(weighted_consensus())
        self.assertEqual(p.status,"stalled")
        self.assertEqual(k.count,4)
        self.assertEqual(f.count,2)
        for v in "xy":
            self.assertEqual(p.known_after["f",v],0)
            self.assertNotIn(("d",v),p.known_after)
            self.assertNotIn(("e",v),p.known_after)
        p,k,f = check(weighted_consensus(1))
        self.assertEqual(p.status,"verified")
        self.assertTrue(any("masked-signature" in s.labels for s in p.steps))
        self.assertTrue(p.metric_certificate().is_isometric_embedding)

    def test_all_partial_split_observations(self):
        # Exhaustive ternary observation states of D,E over two columns.
        # The independent oracle checks full-Gram realizations.
        ex = split()
        rows,cols = ex.observation.rows,ex.observation.columns
        positions = tuple(product("de",cols))
        for states in product((None,0,1),repeat=len(positions)):
            observed = [("a","xy")]
            known = {("a",v) for v in cols}
            for (u,v),b in zip(positions,states):
                if b is not None:
                    known.add((u,v))
                if b==1:
                    observed.append((u,v))
            o = observe(_start(observed),rows,cols,known)
            p = solve_masked(o,ex.gram)
            full = full_gram_control(o,ex.gram)
            self.assertTrue(p.verify())
            if full.count==1:
                self.assertEqual(p.status,"verified")
                self.assertEqual(_edges(p.result),full.positives)
            elif full.count==0:
                self.assertIn(p.status,("infeasible","inconsistent_gram"))
                self.assertIsNone(p.result)
            else:
                self.assertEqual(p.status,"stalled")

    def test_validation_and_budgets(self):
        ex = split(1)
        o = ex.observation
        with self.assertRaises(ValueError):
            observe(o.term,o.rows,o.columns,{("a","x"),("a","y")})
        with self.assertRaises(ValueError):
            observe(o.term,o.rows,o.columns,o.known|{("d","outside")})
        with self.assertRaises(ValueError):
            solve_masked(o,ex.gram,max_patterns=0)
        with self.assertRaises(ValueError):
            solve_masked(o,ex.gram,diagonal=1)
        p = solve_masked(o,ex.gram,mode="pool")
        self.assertTrue(p.verify())
        self.assertTrue(context_equal(p.result,solve_masked(o,ex.gram).result))
        self.assertEqual(kernel_control(o,p.discovery,max_patterns=1).status,"width_limited")
        self.assertEqual(full_gram_control(o,ex.gram,max_assignments=1).status,"budget_limited")


if __name__=="__main__":
    unittest.main()
