"""Independent explicit Gram and quotient controls for symbolic groups."""
import unittest
from fractions import Fraction as F
from itertools import product

from category_equations import from_operator
from sympy import Matrix, eye
from lattice_filtration_equations.symbolic_group_lattice import (
    GeneratorGroup as G, GroupVector, symbolic_group_lattice as lattice,
)


def explicit(groups, edges, r):
    """Expand small reference only, from separately supplied directed blocks."""
    keys = [g.at(i) for g in groups for i in range(g.size)]
    gram = r*eye(len(keys))
    for a, b, w in edges:
        for i in range(a.size):
            for j in range(b.size):
                col = Matrix([int(k in (a.at(i), b.at(j))) for k in keys])
                gram += w*col*col.T
    return keys, gram


def quadratic(gram, x):
    col = Matrix(x)
    return (col.T*gram*col)[0]


class SymbolicGroupTests(unittest.TestCase):
    def setUp(self):
        _, _, self.C = from_operator(lambda a, b: None)

    def check_reference(self, model, groups, edges, r, signs=None):
        keys, gram = explicit(groups, edges, r)
        self.assertEqual(model.rank, len(keys))
        self.assertEqual(model.determinant().evaluate(), gram.det())
        for i, a in enumerate(keys):
            for j, b in enumerate(keys):
                self.assertEqual(model.entry(a, b), gram[i, j])
        x = {keys[0]: -2, keys[-1]: 3}
        y = {keys[0]: 1, keys[-1]: 2}
        xv, yv = (Matrix([v.get(k, 0) for k in keys]) for v in (x, y))
        self.assertEqual(model.pairing(x, y), (xv.T*gram*yv)[0])
        if signs is None:
            return
        v = Matrix([signs[g] for g, _ in keys])
        line = model.bipartite_relation()
        self.assertTrue(model.cancels(line))
        self.assertEqual(model.norm_squared(line), (v.T*gram*v)[0])
        Q = model.quotient()
        proj = gram-(gram*v)*(gram*v).T/(v.T*gram*v)[0]
        pivot = keys.index(Q.pivot)
        kept = [i for i in range(len(keys)) if i != pivot]
        qgram = proj.extract(kept, kept)
        self.assertEqual(Q.rank, len(keys)-1)
        self.assertEqual(Q.determinant().evaluate(), qgram.det())
        for i, a in enumerate(keys):
            for j, b in enumerate(keys):
                self.assertEqual(Q.entry(a, b), proj[i, j])
        self.assertEqual(Q.norm_squared(line), 0)
        self.assertEqual(Q.norm_squared(x), Q.norm_squared(Q.coordinates(x)))
        # Every indicator cut checked on the actual Gram after sign change.
        # The level-set proof in the chapter makes this reference exhaustive
        # for the minimum, not a heuristic bounded SVP search.
        original, quotient = [], []
        for bits in product((0, 1), repeat=len(keys)):
            if not any(bits):
                continue
            z = [sign*bit for sign, bit in zip(v, bits)]
            original.append(quadratic(gram, z))
            if not all(bits):
                quotient.append(quadratic(proj, z))
        self.assertEqual(model.shortest_squared(), min(original))
        self.assertEqual(Q.shortest_squared(), min(quotient))
        # Independent bounded integer-vector negative control as well.
        for vals in product((-1, 0, 1), repeat=len(keys)):
            if any(vals):
                self.assertGreaterEqual(quadratic(gram, vals), min(original))
            if any(vals) and quadratic(proj, vals) != 0:
                self.assertGreaterEqual(quadratic(proj, vals), min(quotient))

    def test_complete_families(self):
        for p, q in ((1, 1), (1, 3), (3, 1), (2, 2), (2, 3)):
            for m, r in ((F(1), F(1)), (F(3, 2), F(1, 4)), (F(1, 5), F(7, 3))):
                with self.subTest(p=p, q=q, m=m, r=r):
                    a, b = G("A", p), G("B", q)
                    L = lattice(self.C(a)*self.C(b), weight=m, regularizer=r)
                    self.check_reference(L, (a, b), [(a, b, m)], r, {a: 1, b: -1})
                    self.assertEqual(L.determinant().factors,
                        ((r, 1), (r+q*m, p-1), (r+p*m, q-1), (r+(p+q)*m, 1)))
                    self.assertEqual(L.shortest_squared(), min((p+q)*r, r+m*min(p,q)))
                    self.assertEqual(L.quotient().shortest_squared(),
                        m*min(p,q)+r*F(p+q-1,p+q))

    def test_blocks_and_nonuniform_bridge(self):
        a,b,d,e = G("A",2),G("B",1),G("D",2),G("E",1)
        C = self.C
        path = C(a)*C(b)+C(b)*C(d)
        L = lattice(path)
        # Reorientation is not graph equality, but the metric is identical.
        self.assertNotEqual(path, C(a,d)*C(b))
        merged = lattice(C(a,d)*C(b))
        self.assertEqual(L.pairs, merged.pairs)
        self.assertEqual(L.determinant().factors, merged.determinant().factors)
        self.check_reference(L,(a,b,d),[(a,b,1),(b,d,1)],1,{a:1,b:-1,d:1})
        rectangle = C(a,b)*C(d,e)
        self.assertEqual(rectangle, C(a)*C(d)+C(a)*C(e)+C(b)*C(d)+C(b)*C(e))
        L = lattice(rectangle, weights={(a,d):F(3,2)}, regularizer=F(2,3))
        self.check_reference(L,(a,b,d,e),[(a,d,F(3,2)),(a,e,1),(b,d,1),(b,e,1)],
                             F(2,3),{a:1,b:1,d:-1,e:-1})
        sparse = lattice(C(a)*C(b)+C(b)*C(d)+C(d)*C(e))
        self.check_reference(sparse,(a,b,d,e),[(a,b,1),(b,d,1),(d,e,1)],
                             1,{a:1,b:-1,d:1,e:-1})
        odd = lattice(path+C(a)*C(d))
        self.check_reference(odd,(a,b,d),[(a,b,1),(b,d,1),(a,d,1)],1)
        self.assertFalse(odd.cancels(GroupVector({a:1,b:-1,d:1})))
        with self.assertRaises(ValueError):
            odd.quotient()

    def test_union_removal_restriction_and_overlap(self):
        a,b,c = G("A",2),G("B",3),G("C",1)
        C = self.C
        edge = C(a)*C(b)
        L = lattice(edge+edge)
        self.assertEqual(L.logical_features, 6)
        self.assertEqual(L.directed_blocks, 1)
        self.assertEqual(lattice(edge+C(b)*C(a)).entry(a.at(0),b.at(0)),2)
        removed = lattice(edge+C(b)*C(c)-C(b)*C(c), groups=(a,b,c))
        self.assertEqual(removed.rank,6)
        self.assertEqual(removed.logical_features,6)
        self.assertEqual(removed.entry(c.at(0),c.at(0)),1)
        self.check_reference(removed,(a,b,c),[(a,b,1)],1)
        with self.assertRaises(ValueError):
            removed.quotient()
        R = L.restrict({a:range(1), b:{1}})
        self.assertEqual(R.rank,2)
        self.assertEqual(R.entry(a.at(0),a.at(0)),4)
        self.assertEqual(lattice(C(G("A",1))*C(G("B",1))).diagonal[G("A",1)],2)
        with self.assertRaises(ValueError):
            R.entry(b.at(0),a.at(0))
        for bad in (C(a)*C(a), C(a)*C(G("A",3)), C(a)*C("ordinary")):
            with self.assertRaises(ValueError):
                lattice(bad)
        with self.assertRaises(ValueError):
            lattice(edge, regularizer=0)
        with self.assertRaises(TypeError):
            lattice(edge, weight=1.0)

    def test_real_not_integral_and_quotient_cross(self):
        a,b=G("A",2),G("B",2)
        L=lattice(self.C(a)*self.C(b))
        self.assertEqual(L.split_index,4)
        self.assertEqual(L.constant_gram(),((6,4),(4,6)))
        u={a.at(0):1,a.at(1):-1}
        self.assertEqual(L.pairing(u,GroupVector({a:1,b:2})),0)
        self.assertEqual(L.pairing(u,{b.at(0):1}),0)
        self.assertEqual(L.entry(a.at(0),a.at(1)),0)
        self.assertEqual(L.quotient().entry(a.at(0),a.at(1)),F(-1,4))
        v=GroupVector({a:2,b:-1},{a.at(0):-1,b.at(1):2})
        explicit_v={a.at(0):1,a.at(1):2,b.at(0):-1,b.at(1):1}
        self.assertEqual(L.norm_squared(v),L.norm_squared(explicit_v))
        self.assertFalse(L.cancels(v))
        # e_A has group sum 1, not divisible by size 2.
        self.assertNotEqual(1 % a.size,0)

    def test_million_groups(self):
        a,b=G("A",10**6),G("B",10**6)
        L=lattice(self.C(a)*self.C(b))
        self.assertEqual(L.rank,2_000_000)
        self.assertEqual(L.logical_features,10**12)
        self.assertEqual(L.storage_counts(), {
            "groups":2,"directed_blocks":1,"weighted_blocks":1,"diagonal_scalars":2,
            "materialized_generators":0,"materialized_pair_features":0,
            "materialized_full_gram_entries":0})
        self.assertEqual(L.norm_squared(L.bipartite_relation()),2_000_000)
        self.assertEqual(len(L.bipartite_relation().constants),2)
        self.assertEqual(len(L.determinant().factors),4)
        self.assertEqual(L.quotient().entry(a.at(3),b.at(8)),F(2_000_001,2_000_000))
        self.assertEqual(L.shortest_squared(),1_000_001)
        self.assertEqual(L.restrict({a:range(a.size)}).rank,1_000_000)


if __name__ == "__main__":
    unittest.main()
