import unittest
from itertools import product

from lattice_filtration_equations.categorical_foundations import (
    Frame,State,associativity_obstruction,finite_states,same_class,
)
from lattice_filtration_equations.categorical_examples import (
    exhaustive,typed_example,geometric_example,nonmonotone_gram,completion_example,
)
from lattice_filtration_equations.graph_completion import _edges
from lattice_filtration_equations.semantics import context_equal


class CategoricalFoundationsTests(unittest.TestCase):
    def test_exhaustive(self):
        self.assertEqual(exhaustive(),(16,256,4096,1296))

    def test_obstructions(self):
        f = Frame(tuple("xy"))
        C,I,O = f.C,f.I,f.O
        left,right = associativity_obstruction(f,"x","y")
        self.assertEqual(_edges(left),frozenset())
        self.assertEqual(_edges(right),frozenset({("x","y")}))
        self.assertFalse(context_equal(left,right))
        with self.assertRaises(ValueError):
            f.state(C(I)*O)
        self.assertTrue(I==f.unit)
        self.assertFalse(context_equal(I,f.unit))
        with self.assertRaises(ValueError):
            f.state(I)
        self.assertFalse(same_class(f,f.tensor(C("x"),C("y")),f.tensor(C("y"),C("x"))))
        self.assertFalse(same_class(f,f.tensor(f.bottom,C("x")),f.bottom))
        with self.assertRaises(ValueError):
            f.state(C(O))
        with self.assertRaises(ValueError):
            f.state(Frame(tuple("xy")).C("x"))

    def test_refinement_tensor(self):
        f = Frame(tuple("xyz"))
        a,b,c = (f.C(x) for x in f.labels)
        i = f.inclusion(a,a+b)
        j = f.inclusion(a+b,a+b+c)
        k = f.inclusion(b,b+c)
        h = f.inclusion(b+c,a+b+c)
        self.assertEqual(i.then(j).tensor(k.then(h)),i.tensor(k).then(j.tensor(h)))
        self.assertEqual(f.inclusion(a,a).then(i),i)
        self.assertEqual(i.then(f.inclusion(a+b,a+b)),i)
        with self.assertRaises(ValueError):
            j.then(i)

    def test_typed_category(self):
        f,a,b,c = typed_example()
        self.assertEqual(a.then(b).then(c),a.then(b.then(c)))
        with self.assertRaises(ValueError):
            a.then(c)
        plain = f.C("a")*f.C("b")
        with self.assertRaises(ValueError):
            f.arrow(plain)
        identity = f.boundary_identity(("a",))
        self.assertIn(("a","a"),_edges(identity.term*plain))
        self.assertNotIn(("a","a"),_edges(plain))
        # Characterization as a full subcategory of the Karoubi envelope:
        # e_A*m=m=m*e_B iff m has typed boundaries and both cliques.
        small = Frame(("x",))
        for s in finite_states(small):
            m = small.term(s)
            for A,B in product(((),("x",)),repeat=2):
                e,g = (small.boundary_identity(v).term for v in (A,B))
                fixed = context_equal(e*m,m) and context_equal(m*g,m)
                expected = (not s.passes and s.sinks==frozenset(A)
                            and s.sources==frozenset(B)
                            and frozenset(product(A,repeat=2))<=s.edges
                            and frozenset(product(B,repeat=2))<=s.edges)
                self.assertEqual(fixed,expected)
        # Distinct parallel morphisms are retained.
        f = Frame(tuple("ab"))
        base = f.boundary_identity(("a",)).then(f.boundary_identity(("a",)))
        larger = f.arrow(f.term(State(base.source,base.target,base.state.edges|{("b","b")})))
        self.assertNotEqual(base,larger)

    def test_geometric_functor(self):
        p,q,r = geometric_example()
        self.assertTrue(r.lattice_map().is_isometric_isomorphism)
        self.assertEqual(p.then(q).lattice_map(3),p.lattice_map(3).then(q.lattice_map(3)))
        self.assertEqual(p.inverse().lattice_map(),p.lattice_map().inverse())
        self.assertEqual(nonmonotone_gram()[2],-1)
        with self.assertRaises(ValueError):
            p.frame.relabel(p.frame.term(p.source),("a","a","b"))

    def test_deduction_as_arrow(self):
        a = completion_example()
        self.assertTrue(a.source.passes and a.target.passes)
        self.assertEqual(a.source.sinks,a.target.sinks)
        self.assertEqual(a.source.sources,a.target.sources)
        self.assertEqual(a.target.edges-a.source.edges,{("e","y")})
        self.assertNotEqual(a.source,a.target)


if __name__=="__main__":
    unittest.main()
