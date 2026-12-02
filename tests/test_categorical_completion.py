import unittest
from itertools import product
from lattice_filtration_equations.categorical_foundations import Frame,State,finite_states,subsets
from lattice_filtration_equations.categorical_completion import (
    rectangle,idempotent,least_idempotent,KaroubiObject,KaroubiArrow,
    arrow_condition,isomorphic,iso_pair,split_karoubi,boundary_split,
    EdgeCospan,boundary_cospan,boundary_from_cospan,nonpass_cospan,cospan_lift,
    edge_cospans,cospan_product,product_mediator,compact_cup,
)
from lattice_filtration_equations.completion_categories_examples import (
    exhaustive,boundary_example,cospan_example,product_example,
)


class CategoricalCompletionTests(unittest.TestCase):
    def test_exhaustive_singleton(self):
        n,i,h,k,s = exhaustive()
        self.assertEqual((n,i),(16,14))
        self.assertGreater(h,0)
        self.assertGreater(k,i)
        self.assertGreater(s,0)

    def test_two_label_idempotents(self):
        f = Frame(tuple("ab"))
        states = tuple(finite_states(f))
        count = 0
        for a in states:
            term = f.term(a)
            squared = f.state(f.tensor(term,term))
            self.assertEqual(squared==a,idempotent(a))
            self.assertEqual(f.state(least_idempotent(f,term)),squared)
            count += int(idempotent(a))
        self.assertEqual(len(states),512)
        self.assertEqual(count,322)

    def test_boundary_splitting(self):
        f,good,bad,u,v = boundary_example()
        self.assertIsNotNone(boundary_split(good))
        self.assertIsNone(boundary_split(bad))
        self.assertEqual(u.then(v).state,bad.state)
        self.assertEqual(v.then(u),u.target.identity)
        # All endomorphisms of a singleton boundary in the two-label
        # frame: independently enumerate candidate splitting objects.
        a = frozenset("a")
        for e in subsets(rectangle(f.universe,f.universe)):
            if not rectangle(a,a)<=e:
                continue
            endo = f.arrow(f.term(State(a,a,e)))
            candidates = [b for b in subsets(f.labels) if rectangle(b,b)==e and a<=b]
            self.assertEqual(boundary_split(endo) is not None,bool(candidates))
        with self.assertRaises(ValueError):
            KaroubiObject(f,State(a,a,frozenset()))

    def test_cospan_functors(self):
        a,b = cospan_example()
        self.assertEqual(cospan_lift(a).then(cospan_lift(b)),cospan_lift(a.then(b)))
        self.assertEqual(nonpass_cospan(cospan_lift(a)),a)
        with self.assertRaises(ValueError):
            boundary_from_cospan(a.dagger())
        # All cospan homs and all pairs of cliques on a two-label frame.
        f = a.frame
        for x,y in product(subsets(f.labels),repeat=2):
            for c in edge_cospans(f,rectangle(x,x),rectangle(y,y)):
                self.assertEqual(boundary_cospan(boundary_from_cospan(c)),c)

    def test_nonpass_equivalence_and_pass_obstruction(self):
        f = Frame(tuple("ab"))
        e = frozenset({("a","a"),("b","a")})
        a = KaroubiObject(f,State(frozenset("a"),frozenset("b"),e))
        b = KaroubiObject(f,State(frozenset(),frozenset(),e))
        m,n = iso_pair(a,b)
        self.assertEqual(m.then(n),a.identity)
        self.assertEqual(n.then(m),b.identity)
        p = KaroubiObject(f,State(a.state.sinks,a.state.sources,e,True))
        q = KaroubiObject(f,State(b.state.sinks,b.state.sources,e,True))
        self.assertFalse(isomorphic(p,q))
        self.assertFalse(isomorphic(a,p))
        with self.assertRaises(ValueError):
            nonpass_cospan(p.identity)
        with self.assertRaises(ValueError):
            iso_pair(p,q)

    def test_covering_product_universal(self):
        product_example()
        f = Frame(tuple("ab"))
        edges = subsets(rectangle(f.universe,f.universe))
        tested = 0
        for x,y in product(edges,repeat=2):
            proj = cospan_product(f,x,y)
            if proj is None:
                # Necessary hom-cardinality test at all test objects.
                self.assertFalse(any(all(len(edge_cospans(f,z,p))==
                    len(edge_cospans(f,z,x))*len(edge_cospans(f,z,y))
                    for z in edges) for p in edges))
                continue
            a,b = proj
            for z in edges:
                cones = tuple(product(edge_cospans(f,z,x),edge_cospans(f,z,y)))
                mediators = edge_cospans(f,z,a.source)
                images = [(m.then(a),m.then(b)) for m in mediators]
                self.assertEqual(set(images),set(cones))
                self.assertEqual(len(images),len(set(images)))
                for u,v in cones:
                    self.assertIn(product_mediator(u,v),mediators)
                    tested += 1
        self.assertGreater(tested,0)

    def test_dagger_compact(self):
        f = Frame(tuple("ab"))
        for e in subsets(rectangle(f.universe,f.universe)):
            i = EdgeCospan.identity(f,e)
            c = compact_cup(f,e)
            self.assertEqual(c.tensor(i).then(i.tensor(c.dagger())),i)
            self.assertEqual(i.tensor(c).then(c.dagger().tensor(i)),i)


if __name__=="__main__":
    unittest.main()
