import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame,State,finite_states
from lattice_filtration_equations.categorical_completion import KaroubiObject,KaroubiArrow
from lattice_filtration_equations.hom_enrichment import bits,dependencies,ZeroArrow,PASS
from lattice_filtration_equations.passing_categories import reverse_arrow
from lattice_filtration_equations.residuation import (
    right_factor,left_factor,ordinary_plan,principal_terms,principal_composition,
)
from lattice_filtration_equations.residuation_examples import exhaustive,cover_example,obstructions


class ResiduationTests(unittest.TestCase):
    def test_singleton_actual_adjunctions(self):
        self.assertEqual(exhaustive(),(71598,319804,48212,23386,39284,32314,10198))

    def test_two_label_cover(self):
        a,b,r,x,y = cover_example()
        self.assertEqual(dict(r.plan.clauses),{
            ("right","a"):frozenset({("right","a"),PASS}),
            ("edge","a","b"):frozenset({("left","b"),("edge","a","b")})})
        self.assertTrue(x.leq(r.factor) and y.leq(r.factor))
        self.assertFalse(x.leq(y) or y.leq(x))
        # Compare with every balanced state, not just generated ideals.
        f = a.source.frame
        d = dependencies(a.target,b.target)
        feasible = exact = 0
        minimal = []
        for s in finite_states(f):
            v = ZeroArrow.lift(KaroubiArrow(a.target,b.target,s))
            feasible += a.then(v).leq(b)
            if a.then(v)==b:
                exact += 1
                minimal.append(s)
            self.assertEqual(a.then(v).leq(b),v.leq(r.factor))
        self.assertEqual((feasible,exact),(16,9))
        self.assertEqual(sum(not any(t!=s and t.leq(s) for t in minimal)
                             for s in minimal),4)

    def test_typed_dependencies_and_reversal(self):
        f = Frame(("a","b"))
        z = frozenset()
        p = KaroubiObject(f,f.state(f.unit))
        q = KaroubiObject(f,State(z,frozenset("a"),z,True))
        t = KaroubiObject(f,State(frozenset("b"),z,z,True))
        a = ZeroArrow.lift(KaroubiArrow(p,q,State(z,frozenset("a"),z)))
        b = ZeroArrow.lift(KaroubiArrow(p,t,State(z,frozenset("a"),
                                                frozenset({("a","b")}))))
        r = right_factor(a,b)
        self.assertTrue(r.exact)
        d = dependencies(q,t)
        self.assertTrue(d.is_ideal(d.ideal(r.factor.ordinary)))
        self.assertEqual(d.ideal(r.factor.ordinary),
                         {PASS,("left","b"),("right","a"),("edge","a","b")})
        # Independent fixed point check in the two-label frame.
        for s in finite_states(f):
            if q.state.multiply(s)!=s or s.multiply(t.state)!=s:
                continue
            self.assertEqual(a.ordinary.state.multiply(s).leq(b.ordinary.state),
                             s.leq(r.factor.ordinary.state))
        dual = left_factor(ZeroArrow.lift(reverse_arrow(a.ordinary)),
                           ZeroArrow.lift(reverse_arrow(b.ordinary)))
        self.assertEqual(dual.factor.ordinary,reverse_arrow(r.factor.ordinary))
        self.assertTrue(dual.exact)

    def test_formal_zero_and_strict_residual(self):
        r,s,m,pieces = obstructions()
        self.assertIsNone(r.factor.ordinary)
        self.assertNotEqual(r.composite,r.bound)
        self.assertFalse(s.exact)
        self.assertEqual(len(pieces),4)
        self.assertEqual(m.state.edges,{("x","x")})

    def test_empty_frame_and_zero_cases(self):
        f = Frame(())
        p = KaroubiObject(f,f.state(f.unit))
        d = dependencies(p,p)
        arrows = [ZeroArrow(p,p)]+[ZeroArrow.lift(d.arrow(i)) for i in d.ideals()]
        for a,b,x in product(arrows,repeat=3):
            r,l = right_factor(a,b),left_factor(a,b)
            self.assertEqual(a.then(x).leq(b),x.leq(r.factor))
            self.assertEqual(x.then(a).leq(b),x.leq(l.factor))
        self.assertEqual(right_factor(ZeroArrow(p,p),ZeroArrow(p,p)).factor,
                         ZeroArrow.identity(p))
        self.assertFalse(right_factor(ZeroArrow(p,p),ZeroArrow.identity(p)).exact)

    def test_types(self):
        f = Frame(("x",))
        p = KaroubiObject(f,f.state(f.unit))
        q = KaroubiObject(f,f.state(f.bottom))
        with self.assertRaises(ValueError):
            right_factor(ZeroArrow(p,p),ZeroArrow(q,q))
        with self.assertRaises(ValueError):
            left_factor(ZeroArrow(p,p),ZeroArrow(q,q))
        with self.assertRaises(ValueError):
            principal_composition(p.identity,q.identity)


if __name__=="__main__":
    unittest.main()
