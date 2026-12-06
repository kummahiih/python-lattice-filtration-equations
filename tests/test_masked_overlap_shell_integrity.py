"""Adversarial replay controls and independent finite mathematical oracles."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from collections import Counter
from types import SimpleNamespace
from category_equations import from_operator

from lattice_filtration_equations.masked_deduction import observe, solve_masked, full_gram_control
from lattice_filtration_equations.overlap_deduction import solve_overlap
from lattice_filtration_equations.projection_examples import positive_example
from lattice_filtration_equations.deduction_examples import _start
from lattice_filtration_equations.saturation import saturate
from lattice_filtration_equations.egraph import RewriteWitness
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.shell_counts import orthogonal_shell_counts
from lattice_filtration_equations.quantization import orthogonal_quantization
from lattice_filtration_equations.equal_classification import classify_equal


class MaskedOverlapShellIntegrityTests(unittest.TestCase):
    def test_masked_and_overlap_evidence_is_reusable_and_binary(self):
        obs = observe(_start(()),("a","b"),("x",),())
        gram = ((2,1),(1,2))
        m = solve_masked(obs,gram)
        self.assertTrue(m.verify())
        self.assertEqual(m.status,"verified")
        self.assertFalse(replace(m,steps=iter(m.steps)).verify())
        s=m.steps[0]
        bad=replace(s,forced=tuple((u,v,float(b)) for u,v,b in s.forced))
        self.assertFalse(replace(m,steps=(bad,*m.steps[1:])).verify())
        self.assertFalse(replace(m,discovery=SimpleNamespace(
            gram=gram,regularizer=1,verify=lambda: True,raw=())).verify())
        o=solve_overlap(obs,gram,diagonal=False)
        self.assertTrue(o.verify())
        self.assertEqual(o.status,"verified")
        self.assertFalse(replace(o,steps=iter(o.steps)).verify())
        s=o.steps[0]
        inf=replace(s.inference,products=tuple((u,w,v,float(b)) for u,w,v,b in s.inference.products))
        self.assertTrue(s.inference.products)
        self.assertFalse(replace(o,steps=(replace(s,inference=inf),*o.steps[1:])).verify())

    def test_projected_local_evidence_cannot_use_inexact_choices(self):
        ex=positive_example()
        p=solve_overlap(ex.observation,ex.gram,overlap_mode="projected")
        self.assertTrue(p.verify())
        s=next(s for s in p.steps if s.inference.projection is not None
               and any(a.choices for a in s.inference.projection.local))
        evidence=s.inference.projection
        a=next(a for a in evidence.local if a.choices)
        bad=replace(a,choices=tuple(tuple(float(b) for b in row) for row in a.choices))
        changed=replace(evidence,local=tuple(bad if v is a else v for v in evidence.local))
        step=replace(s,inference=replace(s.inference,projection=changed))
        self.assertFalse(replace(p,steps=tuple(step if v is s else v for v in p.steps)).verify())

    def test_graph_extraction_witness_and_cost(self):
        _,_,C=from_operator(lambda a,b: None)
        t=C("a")*C("x")+C("a")*C("y")
        w=saturate(t,mode="plain",max_rounds=2)
        self.assertTrue(w.verify())
        self.assertFalse(replace(w,witnesses=()).verify())
        self.assertFalse(replace(w,witnesses=iter(w.witnesses)).verify())
        self.assertFalse(replace(w,witnesses=(RewriteWitness("extraction",C("z"),C("z")),)).verify())
        self.assertFalse(replace(w,cost=float(w.cost)).verify())

    def test_shell_replay_and_rational_cutoff_against_direct_box(self):
        L=Lattice("rational",((F(1,2),0),(0,F(3,2))))
        bound=F(7,4)
        w=orthogonal_shell_counts(L,bound)
        self.assertTrue(w.verify(L))
        oracle=Counter(F(x*x,2)+F(3*y*y,2) for x,y in product(range(-3,4),repeat=2)
                       if F(x*x,2)+F(3*y*y,2)<=bound)
        self.assertEqual(w.counts,tuple(oracle[F(i,w.scale)] for i in range(len(w.counts))))
        self.assertFalse(replace(w,counts=(1,3,0,2)).verify(L))
        self.assertFalse(replace(w,counts=(True,*w.counts[1:])).verify(L))
        self.assertFalse(replace(w,scale=2.0).verify(L))
        self.assertFalse(w.verify(L,max_degree=1))
        self.assertFalse(w.verify(Lattice("different",((1,0),(0,1)))))

    def test_quantization_scale_invariance_and_forged_normalization(self):
        L=Lattice("rectangular",((1,0),(0,4)))
        q=orthogonal_quantization(L)
        self.assertTrue(q.verify(L))
        self.assertEqual(q.mean_squared_error,F(5,12))
        self.assertEqual(q.normalized_second_moment.radicand,F(25,2304))
        scaled=orthogonal_quantization(Lattice("scaled",((3,0),(0,12))))
        self.assertEqual(q.normalized_second_moment.compare(scaled.normalized_second_moment),0)
        self.assertFalse(replace(q,squared_covolume=4.0).verify(L))
        self.assertFalse(replace(q,normalized_second_moment=replace(
            q.normalized_second_moment,radicand=F(1,144))).verify(L))

    def test_equal_family_wall_and_invalid_quotients(self):
        for sign in (-1,1):
            wall=classify_equal(1,sign*F(3,5))
            self.assertTrue(wall.verify())
            self.assertEqual(wall.canonical_ranks,(0,4))
            strict=classify_equal(1,sign*F(61,100))
            self.assertEqual(strict.canonical_ranks,(0,2,4))
            bad=replace(wall,plus=replace(wall.plus,quotients=()))
            self.assertFalse(bad.verify())
            with self.assertRaises(ValueError):
                bad.diagram()
            self.assertFalse(replace(wall,a=1.0).verify())

    def test_three_row_small_oracle_never_certifies_an_ambiguous_solution(self):
        # Two columns, with the first observed and the second unknown.
        # Enumerate independently over all eight hidden binary columns.
        rows,cols=tuple("abc"),("x","y")
        known=tuple((u,"x") for u in rows)
        for observed in ((0,0,0),(1,0,1),(1,1,1)):
            obs=observe(_start(tuple((u,"x") for u,b in zip(rows,observed) if b)),rows,cols,known)
            for hidden in product((0,1),repeat=3):
                g=tuple(tuple(observed[i]*observed[j]+hidden[i]*hidden[j]+int(i==j)
                              for j in range(3)) for i in range(3))
                oracle=full_gram_control(obs,g)
                self.assertEqual(oracle.count,1)
                for mode in ("bits","relational","projected"):
                    p=solve_overlap(obs,g,overlap_mode=mode)
                    self.assertTrue(p.verify())
                    self.assertIn(p.status,("verified","stalled"))
                    self.assertTrue(all(b==int(pair in oracle.positives)
                                        for pair,b in p.known_after.items()))


if __name__=="__main__":
    unittest.main()
