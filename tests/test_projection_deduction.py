import unittest
from dataclasses import replace
from itertools import product

from lattice_filtration_equations.projection_examples import (
    batch,check,positive_example,full_realizations,check_prefix,
)
from lattice_filtration_equations.overlap_deduction import solve_overlap
from lattice_filtration_equations.projection_deduction import projected_pair
from lattice_filtration_equations.masked_deduction import observe
from lattice_filtration_equations.deduction_examples import _start
from lattice_filtration_equations.graph_completion import _edges


class ProjectionTests(unittest.TestCase):
    def test_batch(self):
        for ex in batch():
            with self.subTest(example=ex.name):
                check(ex)

    def test_positive_gain(self):
        ex = positive_example()
        ps,solutions,_ = check(ex)
        before,after = ps[2:]
        self.assertEqual(len(solutions),3)
        self.assertEqual(before.status,after.status)
        self.assertEqual(after.status,"stalled")
        self.assertNotIn(("a","s"),before.known_after)
        self.assertNotIn(("e","s"),before.known_after)
        self.assertEqual(after.known_after["a","s"],1)
        self.assertEqual(after.known_after["e","s"],1)
        s = next(s for s in after.steps if ("a","s",1) in s.inference.forced)
        self.assertEqual(s.inference.projection.pair,("a","b"))
        self.assertEqual(s.inference.bounds,(1,2))
        self.assertEqual(s.labels,("projected-region-difference",))
        self.assertEqual(_edges(s.stars[0][1]),frozenset({("a","s")}))
        self.assertEqual(s.result.sinks,ex.observation.term.sinks)
        self.assertEqual(s.result.sources,ex.observation.term.sources)
        self.assertIs(s.result.operator,ex.observation.term.operator)
        self.assertIn(("rest","outside"),_edges(s.result))
        self.assertIsNone(after.result)
        self.assertFalse(replace(after,projection_tests=0).verify())
        evidence = s.inference.projection
        bad = replace(s,inference=replace(s.inference,projection=replace(evidence,local=())))
        self.assertFalse(replace(after,steps=tuple(bad if x is s else x for x in after.steps)).verify())

    def test_budget_fallback(self):
        ex = positive_example()
        obs = ex.observation
        p = solve_overlap(obs,ex.gram,max_patterns=1,overlap_mode="projected")
        self.assertTrue(p.verify())
        change,bounds,evidence,tests = projected_pair(
            obs,obs.initial(),{},("a","b"),2,p.selected,1)
        self.assertTrue(any(x.choices is None and x.domain is None and x.tests==0 for x in evidence.local))
        self.assertEqual(dict(evidence.domains)["w"],dict(evidence.prior)["w"])
        self.assertIsNone(full_realizations(obs,ex.gram,max_assignments=1)[0])

    def test_local_projection_domains(self):
        # Independent binary enumeration for all 243 ternary masks of
        # a single weighted relation support, with and without bd=0.
        ex = positive_example()
        p = solve_overlap(ex.observation,ex.gram,overlap_mode="off")
        obs = observe(_start(()),tuple("abdef"),("v",),())
        for states in product((None,0,1),repeat=5):
            values = {(u,"v"):b for u,b in zip(obs.rows,states) if b is not None}
            for facts in ({},{("b","d","v"):0}):
                choices = [x for x in product((0,1),repeat=5)
                           if x[0]+x[1]==x[2]+x[3]+2*x[4]
                           and all(s is None or s==b for s,b in zip(states,x))
                           and (not facts or x[1]*x[2]==0)]
                domain = tuple(sorted({x[0]*x[1] for x in choices}))
                _,_,evidence,_ = projected_pair(obs,values,facts,("a","b"),0,p.selected,32)
                self.assertEqual(dict(evidence.domains)["v"],domain)

    def test_two_row_oracle_prefix(self):
        rows,cols = tuple("ab"),tuple("xy")
        frame = tuple(product(rows,cols))
        for states in product((None,0,1),repeat=4):
            observed = tuple(p for p,b in zip(frame,states) if b==1)
            known = {p for p,b in zip(frame,states) if b is not None}
            obs = observe(_start(observed),rows,cols,known)
            for g in (((2,0),(0,2)),((2,1),(1,2)),((3,1),(1,2))):
                solutions,_ = full_realizations(obs,g)
                p = solve_overlap(obs,g,overlap_mode="projected")
                check_prefix(p,solutions)


if __name__=="__main__":
    unittest.main()
