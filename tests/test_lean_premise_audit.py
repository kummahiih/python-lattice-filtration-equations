"""Adversarial Python-premise regressions across earlier Lean-related models."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from types import SimpleNamespace

from lattice_filtration_equations.transformations import Lattice, LatticeMap, identity_matrix
from lattice_filtration_equations.symbolic_maps import atom, identity, prove_equal
from lattice_filtration_equations.transformation_egraph import MapWitness, solve_maps
from lattice_filtration_equations.metric_derivation import MetricTerm, expand_pullback, pairing
from lattice_filtration_equations.exterior_geometry import ExteriorPower, exterior_map, filtration_volumes
from lattice_filtration_equations.guarded_transport import _tensor_map
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.gaussian_mass import mass_interval, shell_counts
from lattice_filtration_equations.coupled_examples import coupled_rank_four, certify_flag, units
from lattice_filtration_equations.a2_blocks import collective_tail, canonical_ranks
from lattice_filtration_equations.factored_certificates import FactoredForm, certify_factored_polygon
from lattice_filtration_equations.geometric_certificates import VerifiedForm
from lattice_filtration_equations.certified_geometry import worked_example


class ProofPremiseAuditTests(unittest.TestCase):
    def test_symbolic_replay_requires_actual_expression_and_extraction(self):
        l = Lattice("line", ((1,),))
        f = atom("f", LatticeMap(l,l,((2,),)))
        self.assertFalse(prove_equal(SimpleNamespace(value=f.value), f))
        self.assertFalse(MapWitness("fake", SimpleNamespace(value=f.value), f).verify())
        with self.assertRaises(ValueError):
            atom(5, f.value)
        w = solve_maps(f.then(identity(l)))
        self.assertTrue(w.verify())
        self.assertFalse(replace(w,witnesses=()).verify())
        self.assertFalse(replace(w,witnesses=iter(w.witnesses)).verify())
        self.assertFalse(replace(w,enodes=float(w.enodes)).verify())
        self.assertFalse(replace(w,witnesses=(MapWitness("extraction",f,f),)).verify())

    def test_metric_pairing_and_exact_expansion(self):
        l = Lattice("line", ((1,),))
        t = Lattice("other", ((4,),))
        f = atom("f", LatticeMap.identity(l))
        g = atom("g", LatticeMap(l,t,((1,),)))
        # Identical coefficient matrices do not make different metrics parallel.
        with self.assertRaises(ValueError):
            pairing(f,g)
        self.assertFalse(MetricTerm(f,g,((1,),)).verify())
        w = expand_pullback(f+f)
        self.assertTrue(w.verify())
        self.assertEqual(w.result,((4,),))
        self.assertFalse(replace(w,result=((4.0,),)).verify())
        self.assertFalse(replace(w.cross[0],cross_term=1).verify())
        self.assertFalse(replace(w.cross[0],matrix=((2.0,),)).verify())
        with self.assertRaises(ValueError):
            w.multiples_of(((1.0,),))

    def test_exterior_grades_and_tensor_factor_addresses_are_distinct(self):
        l = Lattice("cube", identity_matrix(3))
        m = LatticeMap.identity(l)
        one,two = exterior_map(m,1),exterior_map(m,2)
        self.assertEqual(one.matrix,two.matrix)
        self.assertEqual(one.source.gram,two.source.gram)
        self.assertNotEqual(one.source,two.source)
        with self.assertRaises(ValueError):
            one.then(two)
        # Ordered tensor factors must not collide merely because their names
        # contain the separator used in a generated chart name.
        a,b,c,d = (LatticeMap.identity(Lattice(s,((1,),)))
                   for s in ("A:B","C","A","B:C"))
        first,second = _tensor_map(a,b,16),_tensor_map(c,d,16)
        self.assertEqual(first.matrix,second.matrix)
        self.assertNotEqual(first.source,second.source)
        with self.assertRaises(ValueError):
            first.then(second)

    def test_exterior_stage_witnesses_are_exact_and_complete(self):
        l = Lattice("plane", ((1,0),(0,4)))
        stages = rational_filtration(l.gram)
        self.assertEqual(filtration_volumes(l,stages)[-1].det_squared,4)
        with self.assertRaises(ValueError):
            filtration_volumes(l,(stages[0],replace(stages[1],quotient_rank=True),stages[2]))
        with self.assertRaises(ValueError):
            filtration_volumes(l,(stages[0],replace(stages[1],det_squared=1.0),stages[2]))
        with self.assertRaises(ValueError):
            ExteriorPower(l,1).norm_squared({iter((0,)):1,iter((0,)):2})

    def test_gaussian_shell_conventions(self):
        # The two nearest points alone contribute 2 * (1/2) = 1.
        # Previously a truthy 1/2 flag made the graph count just one of them
        # while the arithmetic used half-shift powers, giving upper < 1.
        lo,hi = mass_interval(F(1,2),1,True)
        self.assertEqual(lo,1)
        self.assertGreater(hi,1)
        for flag in (F(1,2),0.5,1,0,"yes"):
            with self.assertRaises(ValueError):
                mass_interval(F(1,2),1,flag)
            with self.assertRaises(ValueError):
                shell_counts(1,duplicate_origin=flag)
        partial = sum(2*F(1,2)**((2*i+1)**2) for i in range(5))
        self.assertLessEqual(lo,partial)
        self.assertLessEqual(partial,hi)

    def test_canonical_flag_replays_missing_and_false_semistability(self):
        _,f = coupled_rank_four()
        self.assertTrue(f.verify())
        self.assertTrue(f.canonical)
        self.assertFalse(replace(f,quotients=()).canonical)
        self.assertFalse(replace(f,cumulative_det_squared=()).verify())
        bad = certify_flag(((1,0,0),(0,4,0),(0,0,25)),units(3),(0,2,3))
        self.assertTrue(bad.verify())
        self.assertFalse(bad.canonical)
        forged = replace(bad,quotients=(replace(bad.quotients[0],semistable=True),
                                        bad.quotients[1]))
        self.assertFalse(forged.verify())
        self.assertFalse(forged.canonical)
        a = collective_tail(2,F(13,4),F(5,4),F(13,4),1,-2)
        self.assertTrue(a.verify())
        self.assertEqual(canonical_ranks(a),(0,2,6))
        self.assertIsNone(canonical_ranks(replace(a,quotients=())))

    def test_factored_form_cannot_supply_its_own_verifier(self):
        class FakeForm(FactoredForm):
            def verify(self,**kwargs):
                return VerifiedForm(1,1,2,F(1,2))
        l = Lattice("unstable", ((1,0),(0,4)))
        # The claimed straight polygon at rank one has determinant 2,
        # contradicted by the actual first axis of determinant 1.
        fake = FakeForm(l,1,1,F(1,2),identity_matrix(2))
        with self.assertRaises(ValueError):
            certify_factored_polygon(l,identity_matrix(2),(0,2),(fake,))
        with self.assertRaises(ValueError):
            certify_factored_polygon(l,identity_matrix(2),(0,2),
                                     (FactoredForm(l,1,1,F(1,2),identity_matrix(2)),))

    def test_level_transport_requires_entire_geometry_certificate(self):
        c = worked_example()
        self.assertTrue(c.verify())
        # Keep the actual level map valid but falsify the geometric target.
        bad = replace(c,target=replace(c.target,slack_factor=F(2)))
        self.assertFalse(bad.verify())
        with self.assertRaises(ValueError):
            bad.level_transport()


if __name__ == "__main__":
    unittest.main()
