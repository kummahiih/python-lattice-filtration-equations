import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame,State,finite_states
from lattice_filtration_equations.categorical_completion import KaroubiObject,KaroubiArrow
from lattice_filtration_equations.hom_enrichment import dependencies,join,meet,ZeroArrow,ReesArrow,FlagArrow,PASS
from lattice_filtration_equations.hom_enrichment_examples import exhaustive,witnesses


class HomEnrichmentTests(unittest.TestCase):
    def test_singleton_actual_table(self):
        h,m,p,j,fail = exhaustive()
        self.assertEqual((h,m),(196,471))
        self.assertEqual((p,j,fail),(1911,191282,7808))

    def test_actual_witnesses_and_quotients(self):
        a,b,z,c = witnesses()
        self.assertEqual(meet(a,b),z)
        self.assertEqual(meet(a,c),z)
        self.assertNotEqual(join(a,b),a)
        f = a.source.frame
        with self.assertRaises(ValueError):
            f.state(f.O)
        self.assertEqual(f.state(f.C()),z.state)
        self.assertNotEqual(ZeroArrow.lift(z),ZeroArrow(z.source,z.target))

    def test_empty_and_two_label_dependencies(self):
        for labels in ((),("a","b")):
            f = Frame(labels)
            z = frozenset()
            p = KaroubiObject(f,f.state(f.unit))
            n = KaroubiObject(f,State(z,z,z))
            q = KaroubiObject(f,State(f.universe,z,z,True))
            t = KaroubiObject(f,State(z,f.universe,z,True))
            states = tuple(finite_states(f))
            for a,b in product((p,n,q,t),repeat=2):
                d = dependencies(a,b)
                ideals = tuple(d.ideals())
                actual = {m for m in states
                          if a.state.multiply(m)==m==m.multiply(b.state)}
                self.assertEqual({d.decode_state(i) for i in ideals},actual)
                self.assertEqual(len(ideals),len(actual))
                for x in d.optional:
                    self.assertTrue(d.is_ideal(d.principal(x)))
                self.assertIn(d.decode_state(frozenset()),actual)
                self.assertIn(d.decode_state(d.optional),actual)
                # Independent upstream realization of extrema.
                for i in (frozenset(),d.optional):
                    self.assertEqual(d.ideal(d.arrow(i)),i)
            d = dependencies(p,q)
            if labels:
                self.assertIn(("left","a"),d.principal(PASS))
            else:
                self.assertEqual(d.optional,{PASS})

    def test_zero_and_rees_categories(self):
        a,b,z,c = witnesses()
        p = a.source
        f = p.frame
        n = KaroubiObject(f,z.state)
        # One mixed typed triple, including formal zeros and original arrows.
        def arrows(x,y):
            d = dependencies(x,y)
            return [ZeroArrow(x,y)]+[ZeroArrow.lift(d.arrow(i)) for i in d.ideals()]
        left,middle,right = arrows(p,n),arrows(n,p),arrows(p,p)
        for x,y,w in product(left,middle,right):
            self.assertEqual(x.then(y).then(w),x.then(y.then(w)))
        for x in left:
            self.assertEqual(ZeroArrow.identity(p).then(x),x)
            self.assertEqual(x.then(ZeroArrow.identity(n)),x)
        for x,y,w in product(left,left,middle):
            self.assertEqual(x.join(y).then(w),x.then(w).join(y.then(w)))
        for x,y,w in product(left,middle,middle):
            self.assertEqual(x.then(y.join(w)),x.then(y).join(x.then(w)))
        for x,y in product(left,middle):
            if x.ordinary is not None and y.ordinary is not None:
                self.assertEqual(ReesArrow.quotient(x.ordinary.then(y.ordinary)),
                                 ReesArrow.quotient(x.ordinary).then(ReesArrow.quotient(y.ordinary)))
        self.assertEqual(ReesArrow.identity(n),ReesArrow(n,n))

    def test_least_completion_and_flag_quotient(self):
        a,b,z,c = witnesses()
        f = a.source.frame
        e = KaroubiObject(f,State(frozenset(),f.universe,frozenset(),True))
        q = KaroubiObject(f,State(f.universe,frozenset(),frozenset(),True))
        d = dependencies(e,q)
        edge = ("edge","x","x")
        m = d.least_with([PASS])
        self.assertEqual(d.ideal(m),d.optional)
        self.assertIsNone(d.least_with([PASS],[edge]))
        self.assertEqual(d.ideal(d.least_with([("left","x")])),
                         {("left","x"),edge})
        self.assertEqual(d.ideal(d.least_with(negative=[PASS])),frozenset())
        self.assertEqual(FlagArrow.quotient(join(a,b)),FlagArrow.quotient(a))
        self.assertNotEqual(ReesArrow.quotient(join(a,b)),ReesArrow.quotient(a))
        self.assertEqual(FlagArrow.quotient(b),FlagArrow.quotient(z))
        p = a.source
        for x,y in product((a,b,z,c),repeat=2):
            u,v = FlagArrow.quotient(x),FlagArrow.quotient(y)
            self.assertEqual(FlagArrow.quotient(join(x,y)),u.join(v))
            self.assertEqual(FlagArrow.quotient(x.then(y)),u.then(v))
            self.assertEqual(FlagArrow.identity(p).then(u),u)
            self.assertEqual(u.then(FlagArrow(p,p)),FlagArrow(p,p))

    def test_wrong_types(self):
        a,b,z,c = witnesses()
        f = a.source.frame
        n = KaroubiObject(f,z.state)
        with self.assertRaises(ValueError):
            ZeroArrow(a.source,n).then(ZeroArrow(a.source,a.source))
        with self.assertRaises(ValueError):
            ReesArrow(a.source,n,a)
        with self.assertRaises(ValueError):
            dependencies(a.source,a.target).arrow({("unknown",)})


if __name__=="__main__":
    unittest.main()
