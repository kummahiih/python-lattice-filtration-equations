"""The exporter is checked separately from Lean's generated proof job."""
import unittest
from dataclasses import replace
from fractions import Fraction as F

from lattice_filtration_equations.lean_guarded_bridge import (
    bridge_examples, export_guarded_lean, _case, _factor, _literal, _matrix,
)
from lattice_filtration_equations.guarded_composition import compose_guarded
from lattice_filtration_equations.ordered_kernel import certify_ordered_kernel
from lattice_filtration_equations.transformations import Lattice,LatticeMap,matmul


class LeanGuardedBridgeTests(unittest.TestCase):
    def test_examples_export_actual_restricted_matrices(self):
        cases=tuple(bridge_examples())
        self.assertEqual(len(cases),4)
        for i,(c,j) in enumerate(cases):
            self.assertTrue(c.verify())
            self.assertTrue(c.allows(j))
            source=export_guarded_lean(c,j)
            self.assertIn("import GuardedMatrixBridge",source)
            self.assertIn("theorem guarded_result",source)
            self.assertIn("theorem restricted_result",source)
            self.assertIn("chain"+str(len(c.steps)-1)+".agreement",source)
            self.assertIn("factorMap",source)
            self.assertNotIn("sorry",source)
        c,j=cases[0]
        self.assertIn("staleEntry",_case(c,j,0,negative_controls=True))
        self.assertIn("badR",_case(c,j,0,negative_controls=True))

    def test_noncoordinate_rational_factor(self):
        c,j=tuple(bridge_examples())[1]
        step=c.steps[0]
        self.assertEqual(j.matrix,((1,),(-1,)))
        d,r,h=_factor(step)
        self.assertEqual((d,r,h),(2,((3,1),),((1,),)))
        self.assertEqual(matmul(h,step.later.matrix),((1,1),))
        self.assertEqual(c.restricted_map(j).matrix,((1,),))

    def test_stale_guard_and_invalid_certificate_rejected(self):
        c,j=next(bridge_examples())
        bad=LatticeMap(j.source,j.target,((1,),(0,)))
        with self.assertRaises(ValueError):
            export_guarded_lean(c,bad)
        with self.assertRaises(ValueError):
            export_guarded_lean(replace(c,guards=()),j)

    def test_literal_only_emission_and_size_bounds(self):
        # Names are not emitted as Lean syntax.
        name="not a Lean identifier; arbitrary label"
        L=Lattice(name,((1,0),(0,4)))
        E=LatticeMap.identity(L)
        B=LatticeMap(L,Lattice("detector",((1,),)),((0,1),))
        c=certify_ordered_kernel(((1,F(1,2)),(0,1)),E,B)
        source=export_guarded_lean(compose_guarded(c),c.inclusion)
        self.assertNotIn(name,source)
        for bad in (True,1.0,"0",F(1),2**256):
            with self.assertRaises(ValueError):
                _literal(bad)
        with self.assertRaises(ValueError):
            _matrix("bad",((1,2),(3,)))


if __name__=="__main__":
    unittest.main()
