import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame,State,finite_states
from lattice_filtration_equations.categorical_completion import (
    KaroubiObject,KaroubiArrow,idempotent,rectangle,
)
from lattice_filtration_equations.passing_categories import (
    hom_count,hom_states,reflection_unit,coreflection_counit,
    reflectable,coreflectable,reverse_arrow,reflect_arrow,coreflect_arrow,
    nonpassing_factorization,factor_reflection,factor_coreflection,
)
from lattice_filtration_equations.passing_categories_examples import (
    exhaustive,obstructions,adjunction_example,
)


class PassingCategoriesTests(unittest.TestCase):
    def test_exhaustive(self):
        result = exhaustive()
        self.assertEqual(result[:2],(14,471))
        self.assertEqual(result[2]+result[3],471)
        self.assertEqual(result[4],result[5])
        self.assertEqual(result[6],result[7])
        self.assertEqual(result[9],result[10])
        self.assertGreater(result[9],0)

    def test_counterexamples(self):
        f,e,g,left,right,m,n,h = obstructions()
        self.assertEqual(f.state(left).edges,{("x","x")})
        self.assertFalse(f.state(right).edges)
        self.assertFalse(idempotent(f.state(f.tensor(f.term(e.state),f.term(g.state)))))
        self.assertEqual(h.state.edges,{("x","x")})
        with self.assertRaises(ValueError):
            reflection_unit(m.target)
        with self.assertRaises(ValueError):
            coreflection_counit(m.target)
        with self.assertRaises(ValueError):
            nonpassing_factorization(m.target.identity)
        self.assertEqual(reverse_arrow(h),reverse_arrow(n).then(reverse_arrow(m)))

    def test_actual_adjoint_arrows(self):
        m,h,n,k = adjunction_example()
        self.assertEqual(reflect_arrow(m),h)
        self.assertEqual(coreflect_arrow(n),k)
        self.assertEqual(reflect_arrow(m.source.identity),h.source.identity)
        self.assertEqual(coreflect_arrow(n.target.identity),k.target.identity)
        self.assertEqual(reflect_arrow(m.then(m.target.identity)),
                         reflect_arrow(m).then(reflect_arrow(m.target.identity)))
        self.assertEqual(coreflect_arrow(n.source.identity.then(n)),
                         coreflect_arrow(n.source.identity).then(coreflect_arrow(n)))

    def test_empty_frame(self):
        f = Frame(())
        for s in finite_states(f):
            a = KaroubiObject(f,s)
            self.assertTrue(reflectable(a) and coreflectable(a))
            self.assertEqual(reflection_unit(a).target,coreflection_counit(a).source)
            for t in finite_states(f):
                b = KaroubiObject(f,t)
                self.assertEqual(hom_count(a,b),len(tuple(hom_states(a,b))))

    def test_two_label_hom_and_universal_factors(self):
        f = Frame(tuple("ab"))
        V,z = f.universe,frozenset()
        p = KaroubiObject(f,State(z,z,z,True))
        q = KaroubiObject(f,State(V,z,z,True))
        top = KaroubiObject(f,State(z,z,rectangle(V,V)))
        self.assertEqual(hom_count(p,top),4)
        self.assertEqual(hom_count(top,p),4)
        self.assertEqual(hom_count(q,top),1)
        self.assertEqual(hom_count(top,q),4)
        # Compare closed hom count with independent fixed-point tests
        # on all 512 states for a genuinely two-label pair.
        for a,b in ((p,q),(q,p),(q,top),(top,q)):
            actual = {s for s in finite_states(f)
                      if a.state.multiply(s)==s==s.multiply(b.state)}
            self.assertEqual(actual,set(hom_states(a,b)))
            self.assertEqual(len(actual),hom_count(a,b))
        for s in hom_states(q,top):
            m = KaroubiArrow(q,top,s)
            h = factor_reflection(m)
            self.assertEqual(reflection_unit(q).then(h),m)
        for s in hom_states(top,reverse_arrow(q.identity).target):
            n = KaroubiArrow(top,reverse_arrow(q.identity).target,s)
            self.assertEqual(factor_coreflection(n).then(coreflection_counit(n.target)),n)


if __name__=="__main__":
    unittest.main()
