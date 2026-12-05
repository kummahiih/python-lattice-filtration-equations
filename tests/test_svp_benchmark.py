import unittest
from dataclasses import replace
from fractions import Fraction as F
from io import StringIO
from contextlib import redirect_stdout
from unittest.mock import patch
import json

from lattice_filtration_equations.svp_benchmark import (
    benchmark_cases,enumerate_shortest,gauss_shortest,run_benchmark,main,
)
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.euclidean_minima import successive_minima


class BenchmarkTests(unittest.TestCase):
    def test_exact_baselines(self):
        for L,wanted in zip(benchmark_cases(),(1,2,1,2,2,2,1)):
            a = enumerate_shortest(L)
            b = enumerate_shortest(L,pair_seed=True)
            c = gauss_shortest(L)
            self.assertEqual((a.squared_length,b.squared_length,c.squared_length),(wanted,)*3)
            self.assertTrue(a.verify() and b.verify() and c.verify())
            self.assertLessEqual(b.candidates,a.candidates)
            self.assertEqual(a.norm_evaluations,2+(a.candidates-1)//2)
            self.assertEqual(b.norm_evaluations,4+(b.candidates-1)//2)
            self.assertFalse(replace(c,squared_length=F(100)).verify())
            self.assertFalse(replace(a,candidates=0).verify())
        shared = benchmark_cases()[5]
        self.assertEqual(enumerate_shortest(shared).candidates,2025)
        self.assertEqual(enumerate_shortest(shared,pair_seed=True).candidates,9)

    def test_benchmark_invariants_and_incomplete_control(self):
        cases = (benchmark_cases()[1],benchmark_cases()[-1])
        rows = run_benchmark(repeat=1,cases=cases)
        self.assertEqual(len(rows),10)
        for i in range(0,len(rows),5):
            group = rows[i:i+5]
            self.assertEqual(tuple(r.method for r in group),("enum-units","enum-pairs","gauss","symbolic","lightweight"))
            self.assertTrue(all(r.exact for r in group[:3]))
            self.assertTrue(all(r.construct_ns>0 and r.verify_ns>0
                                and r.construct_peak_bytes>0 and r.verify_peak_bytes>0
                                and r.construct_norm_calls>0 and r.verify_norm_calls>0 for r in group))
            self.assertEqual(group[3].explicit_proposals,4)
            self.assertEqual(group[4].explicit_proposals,4)
        self.assertTrue(rows[3].exact and rows[4].exact)
        self.assertFalse(rows[-2].exact)
        self.assertFalse(rows[-1].exact)
        self.assertEqual(rows[-1].upper,"5")
        self.assertLessEqual(F(rows[-1].lower),1)

    def test_invalid_budget_and_rational_case(self):
        L = Lattice("rational",((F(1,2),F(1,3)),(F(1,3),F(3,2))))
        self.assertEqual(gauss_shortest(L).squared_length,successive_minima(L).squared_minima[0])
        for fn in (enumerate_shortest,gauss_shortest):
            with self.assertRaises(ValueError): fn(Lattice("line",((1,),)))
        with self.assertRaises(ValueError): enumerate_shortest(L,max_candidates=1)
        with self.assertRaises(ValueError): gauss_shortest(L,max_iterations=0)
        with self.assertRaises(ValueError): run_benchmark(repeat=0)
        with self.assertRaises(ValueError): run_benchmark(cases=())

    def test_cli_json_schema(self):
        rows = run_benchmark(repeat=1,cases=(benchmark_cases()[0],))
        with patch("lattice_filtration_equations.svp_benchmark.run_benchmark",return_value=rows):
            out = StringIO()
            with redirect_stdout(out):
                main(["--repeat","1","--json"])
            data = json.loads(out.getvalue())
            self.assertEqual(len(data["rows"]),5)
            self.assertEqual(data["environment"]["repeat"],1)
            self.assertEqual(data["rows"][-1]["method"],"lightweight")


if __name__=="__main__":
    unittest.main()
