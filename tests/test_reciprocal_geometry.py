"""Exact reciprocal geometry, density and Gaussian enclosure controls."""
import unittest
from fractions import Fraction as F
from itertools import product
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.reciprocal_geometry import (
    PeriodGeometry, crystal_position_density_squared, gaussian_density_bounds,
)


class ReciprocalTests(unittest.TestCase):
    def setUp(self):
        self.p = PeriodGeometry(((2,0,0),(1,3,0)))

    def test_dual_and_density(self):
        p = self.p
        B = Matrix(p.periods)
        R = Matrix(p.reciprocal_periods)
        self.assertEqual(B*R.T,Matrix.eye(2))
        self.assertEqual(R,(B*B.T).inv()*B)
        self.assertEqual(p.reciprocal().reciprocal(),p)
        self.assertEqual(p.density_squared,F(1,36))
        self.assertEqual(p.reciprocal().density_squared,F(36))
        self.assertEqual(p.reciprocal_periods,((F(1,2),F(-1,6),0),(0,F(1,3),0)))
        self.assertEqual(PeriodGeometry(((3,3,0),(1,3,0))).density_squared,p.density_squared)
        self.assertEqual(PeriodGeometry(((4,0,0),(1,3,0))).density_squared,p.density_squared/4)

    def test_cosets_and_phases(self):
        p = self.p
        x = (1,0,0)
        self.assertEqual(p.coordinates(x),(F(1,2),0))
        self.assertEqual(p.ambient(p.coordinates(x)),x)
        self.assertEqual(p.coset((-1,0,0)),p.coset(x))
        self.assertEqual(p.character_phase(x,(1,0)),F(1,2))
        self.assertEqual(p.character_phase((3,0,0),(1,0)),F(1,2))
        points = ((0,0,0),(2,0,0),(1,0,0),(-1,0,0))
        self.assertEqual(len(p.motif_cosets(points)),2)
        self.assertEqual(p.motif_density_squared(points),F(1,9))
        with self.assertRaises(ValueError): p.coordinates((0,0,1))
        with self.assertRaises(ValueError): p.character_phase(x,(F(1,2),0))
        with self.assertRaises(ValueError): p.motif_cosets(points,max_points=2)
        with self.assertRaises(ValueError): p.motif_cosets(())

    def test_crystal_distinct_positions(self):
        from lattice_filtration_equations.geometry import geometric_from_operator,Site,Vector
        from lattice_filtration_equations.crystal import PeriodicCrystal
        _,_,C = geometric_from_operator(2)
        c = PeriodicCrystal(C(Site("A",Vector((0,0))),Site("B",Vector((0,0))),
                              Vector((2,0)),Vector((1,0))),((2,0),(0,3)))
        self.assertEqual(crystal_position_density_squared(c),F(1,9))

    def test_reciprocal_flags(self):
        p = PeriodGeometry(((1,0,0),(0,2,0),(0,0,3)))
        a,b = p.reciprocal_filtrations()
        self.assertEqual(a.vertices,(0,1,2,3))
        self.assertEqual(b.vertices,(0,1,2,3))
        self.assertEqual(a.rank_minima,(1,1,4,36))
        self.assertEqual(b.rank_minima,(1,F(1,9),F(1,36),F(1,36)))
        p = PeriodGeometry(((2,0,0),(1,2,0),(0,0,5)))
        a,b = p.reciprocal_filtrations()
        self.assertEqual(a.vertices,(0,2,3))
        self.assertEqual(b.vertices,(0,1,3))

    def test_exact_gaussian_line(self):
        L = Lattice("line",((4,),))
        q = F(1,16)
        b = gaussian_density_bounds(L,q,radius=1)
        self.assertEqual(b.scale,4)
        self.assertEqual(b.density_squared,F(1,4))
        self.assertEqual(b.centered_lower,1+2*q)
        self.assertEqual(b.upper,1+2*q+2*q**4/(1-q**5))
        self.assertEqual(b.shifted_lower,2-b.upper)
        # Compare with existing independent rank-one infinite tail fixture.
        from lattice_filtration_equations.gaussian_mass import mass_interval
        lo,hi = mass_interval(q,count=2)
        self.assertEqual((b.centered_lower,b.upper),(lo,hi))

    def test_nonorthogonal_gaussian(self):
        L = Lattice("oblique",((2,F(1,2)),(F(1,2),3)))
        q = F(1,4)
        b = gaussian_density_bounds(L,q,radius=1)
        H = b.scale*Matrix(L.gram).inv()
        self.assertTrue(all(v.q == 1 for v in H))
        self.assertTrue((H-Matrix.eye(2)).is_positive_semidefinite)
        def partial(radius):
            return sum(q**int((Matrix(x).T*H*Matrix(x))[0])
                       for x in product(range(-radius,radius+1),repeat=2))
        self.assertEqual(b.centered_lower,partial(1))
        self.assertLessEqual(partial(2),b.upper)
        self.assertLessEqual(partial(3),b.upper)
        c = gaussian_density_bounds(L,q,radius=2)
        self.assertGreaterEqual(c.centered_lower,b.centered_lower)
        self.assertLessEqual(c.upper,b.upper)
        self.assertLess(c.delta_upper,F(1,2))

    def test_invalid_inputs_and_budgets(self):
        for v in ((),((1,0),(2,0)),((1.0,0),),((True,0),),((1,0),(1,))):
            with self.assertRaises(ValueError): PeriodGeometry(v)
        L = Lattice("square",((1,0),(0,1)))
        for q in (0,1,0.5,F(-1,2)):
            with self.assertRaises(ValueError): gaussian_density_bounds(L,q)
        with self.assertRaises(ValueError): gaussian_density_bounds(L,F(1,2),radius=-1)
        with self.assertRaises(ValueError): gaussian_density_bounds(L,F(1,2),radius=4,max_candidates=10)
        with self.assertRaises(ValueError): gaussian_density_bounds(L,F(1,2),radius=1,max_power_bits=2)
        b = gaussian_density_bounds(L,F(1,2),radius=0)
        self.assertEqual(b.centered_lower,1)
        self.assertEqual(b.shifted_lower,0)


if __name__ == "__main__":
    unittest.main()
