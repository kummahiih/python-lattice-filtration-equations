"""Independent small expanded controls for LXXXII; production stays symbolic."""
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

from category_equations import from_operator
from sympy import Matrix
from lattice_filtration_equations.symbolic_group_lattice import (
    GeneratorGroup as G, GroupVector, symbolic_group_lattice as lattice)
from lattice_filtration_equations.symbolic_cuts import minimum_cut


def energy(gram, x):
    return sum(gram[i][j]*x[i]*x[j] for i in range(len(x)) for j in range(len(x)))


class SignedCutsTests(unittest.TestCase):
    def setUp(self):
        _, _, self.C = from_operator(lambda a, b: None)

    def test_exact_cut_against_subsets(self):
        rng = Random(82)
        for n in range(2, 9):
            for _ in range(12):
                a = [[F(0)]*n for _ in range(n)]
                for i in range(n):
                    for j in range(i):
                        a[i][j] = a[j][i] = F(rng.randrange(8), rng.randrange(1, 7))
                cut = minimum_cut(a)
                def weight(s):
                    return sum(a[i][j] for i in s for j in range(n) if j not in s)
                expected = min(weight({i for i in range(n) if mask & (1 << i)})
                               for mask in range(1, (1 << n)-1))
                self.assertEqual(cut.value, expected)
                self.assertEqual(weight(cut.side), expected)
                self.assertTrue(0 < len(cut.side) < n)
                self.assertEqual(cut, minimum_cut(a))
        for bad in ([[0]], [[0, 1], [0, 0]], [[0, -1], [-1, 0]], [[1, 0], [0, 0]]):
            with self.assertRaises(ValueError):
                minimum_cut(bad)
        with self.assertRaises(TypeError):
            minimum_cut([[0, 0.1], [0.1, 0]])

    def test_signed_levels_all_signs(self):
        for a, b in product(range(-6, 7), repeat=2):
            def level(x, k):
                return (1 if x >= k else -1 if x <= -k else 0)
            levels = [(level(a, k), level(b, k)) for k in range(1, max(abs(a), abs(b))+1)]
            self.assertEqual(sum(u for u, _ in levels), a)
            self.assertEqual(sum(v for _, v in levels), b)
            self.assertGreaterEqual((a+b)**2, sum((u+v)**2 for u, v in levels))

    def test_bipartite_reference(self):
        C = self.C
        rng = Random(8201)
        for k in range(3, 9):
            groups = tuple(G(str(i), 1+i%3) for i in range(k))
            term = C(groups[0])*C(groups[1])
            weights = {(groups[0], groups[1]): F(2, 3)}
            for i in range(1, k-1):
                a, b = groups[i:i+2]
                term += C(a)*C(b)
                weights[a, b] = F(rng.randrange(1, 10), rng.randrange(1, 7))
            L = lattice(term, weights=weights, regularizer=F(1, 7))
            for projected in (False, True):
                metric = L.kernel_quotient() if projected else L
                w = L.shortest_witness(projected=projected)
                self.assertEqual(w.squared, L.shortest_squared_reference(projected=projected))
                self.assertEqual(metric.norm_squared(w.vector), w.squared)
                self.assertTrue(metric.is_primitive(w.vector))
                if projected and w.method == "minimum cut":
                    self.assertLessEqual(len(w.vector.constants),len(groups)//2)

    def expanded(self, groups, edges, r):
        keys = [g.at(i) for g in groups for i in range(g.size)]
        n = len(keys)
        gram = [[F(r if i == j else 0) for j in range(n)] for i in range(n)]
        for a, b, w in edges:
            for i, (g, _) in enumerate(keys):
                for j, (h, _) in enumerate(keys):
                    if g == a and h == b:
                        gram[i][i] += w
                        gram[j][j] += w
                        gram[i][j] += w
                        gram[j][i] += w
        return keys, gram

    def check_signed(self, groups, edges, r):
        C = self.C
        term = C(edges[0][0])*C(edges[0][1])
        for a, b, _ in edges[1:]:
            term += C(a)*C(b)
        L = lattice(term, groups=groups, weights={(a,b):w for a,b,w in edges}, regularizer=r)
        keys, gram = self.expanded(groups, edges, r)
        exact = min(energy(gram, x) for x in product((-1, 0, 1), repeat=len(keys)) if any(x))
        w = L.shortest_witness()
        self.assertEqual(w.squared, exact)
        self.assertEqual(L.norm_squared(w.vector), exact)
        self.assertTrue(L.is_primitive(w.vector))
        self.assertEqual(L.determinant().evaluate(), Matrix(gram).det())
        return L

    def test_odd_cycles_and_relaxation_gap(self):
        a,b,d = (G(s,1) for s in "ABD")
        L = self.check_signed((a,b,d), [(a,b,10),(b,d,10),(d,a,1)], F(1,10))
        self.assertEqual(L.shortest_squared(), F(43,10))
        self.assertEqual(L.shortest_squared(projected=True), F(43,10))
        # Double cover binary relaxation: opposite signs cost zero,
        # same signs cost 2w instead of 4w.
        self.assertEqual(F(3,10)+2, F(23,10))
        self.assertLess(F(23,10), L.shortest_squared())
        self.assertEqual(L.kernel_quotient().kernel_rank, 0)
        a,b,d,e,f = (G(s,1) for s in "ABDEF")
        self.check_signed((a,b,d,e,f), [(a,b,3),(b,d,2),(d,e,4),(e,f,2),(f,a,1)], F(2,5))
        a,b,d,e = G("A",2),G("B",1),G("D",2),G("E",1)
        self.check_signed((a,b,d,e), [(a,b,2),(b,d,3),(d,e,2),(e,a,4),(a,d,F(1,7))], F(1,9))

    def test_multiple_kernels_and_isolates(self):
        C = self.C
        a,b,d,e,f = G("A",2),G("B",1),G("D",1),G("E",1),G("F",2)
        groups = (a,b,d,e,f)
        r = F(2,3)
        edges = [(a,b,F(1,2)),(d,e,F(3,4))]
        L = lattice(C(a)*C(b)+C(d)*C(e), groups=groups,
                    weights={(u,v):w for u,v,w in edges}, regularizer=r)
        keys, gram = self.expanded(groups, edges, r)
        M = Matrix(gram)
        V = Matrix([[1 if g == a else -1 if g == b else 0,
                     1 if g == d else -1 if g == e else 0,
                     int(g == f and i == 0), int(g == f and i == 1)] for g,i in keys])
        K = V.T*M*V
        self.assertEqual(K, Matrix.diag(3*r,2*r,r,r))
        P = M-M*V*K.inv()*V.T*M
        Q = L.kernel_quotient()
        self.assertEqual((Q.kernel_rank,Q.rank),(4,3))
        self.assertEqual(Q.kernel_gram_factors, ((3*r,1),(2*r,1),(r,2)))
        self.assertEqual(len(Q.kernel_basis), 3)
        self.assertTrue(L.cancels(Q.kernel_basis[0]))
        self.assertTrue(L.cancels(Q.kernel_basis[1]))
        self.assertEqual(Q.kernel_basis[2].rank,2)
        self.assertTrue(L.cancels(Q.kernel_basis[2].at(1)))
        self.assertEqual(Q.determinant().evaluate(), P.extract([1,2,4],[1,2,4]).det())
        for i,k in enumerate(keys):
            for j,h in enumerate(keys):
                self.assertEqual(Q.entry(k,h), P[i,j])
        p = [[F(P[i,j]) for j in range(len(keys))] for i in range(len(keys))]
        vals = [energy(p,x) for x in product((-1,0,1), repeat=len(keys))]
        w = Q.shortest_witness()
        self.assertEqual(w.squared, min(v for v in vals if v))
        self.assertEqual(Q.norm_squared(w.vector), w.squared)
        self.assertTrue(Q.is_primitive(w.vector))
        self.assertFalse(Q.is_primitive(GroupVector({a:1,b:-1,f:7})))
        x = GroupVector({a:2,b:-2,d:3,f:5}, {a.at(1):1,e.at(0):2})
        self.assertEqual(Q.norm_squared(x), Q.norm_squared(Q.coordinates(x)))
        self.assertTrue(Q.same_class(x,Q.coordinates(x)))
        self.assertFalse(Q.same_class({}, {a.at(1):1}))
        self.assertFalse(Q.is_primitive({a.at(1):2}))
        self.assertTrue(L.is_primitive(x))
        self.assertFalse(L.is_primitive(GroupVector({a:2,b:-2})))
        isolated = lattice(C(f), groups=(f,), regularizer=r)
        Q0 = isolated.kernel_quotient()
        self.assertEqual(Q0.rank, 0)
        self.assertEqual(Q0.determinant().evaluate(), 1)
        self.assertEqual(Q0.determinant().factors, ())
        self.assertEqual(Q0.norm_squared({f.at(1):9}), 0)
        with self.assertRaises(ValueError):
            Q0.shortest_squared()

    def test_mixed_components_and_huge_weak_bridge(self):
        C = self.C
        a,b,d,e,f = (G(s,1) for s in "ABDEF")
        L = lattice(C(a)*C(b)+C(d)*C(e)+C(e)*C(f)+C(f)*C(d), regularizer=F(1,10))
        self.assertEqual(L.kernel_quotient().kernel_rank, 1)
        self.assertEqual(L.shortest_squared(), F(1,5))
        self.assertEqual(L.kernel_quotient().shortest_squared(), F(21,20))
        a,b,d,e = (G(s,10**8+i) for i,s in enumerate("ABDE"))
        L = lattice(C(a)*C(b)+C(b)*C(d)+C(d)*C(e),
                    weights={(b,d):F(1,10**16)}, regularizer=F(1,10**9))
        w = L.shortest_witness()
        self.assertEqual(L.norm_squared(w.vector), w.squared)
        self.assertLess(w.squared, min(L.diagonal.values()))
        self.assertEqual(L.storage_counts()["materialized_generators"],0)
        self.assertEqual(L.shortest_squared_reference(), w.squared)
        Q = L.kernel_quotient()
        self.assertEqual(Q.norm_squared(Q.shortest_witness().vector), Q.shortest_squared())
        huge = G("isolated",10**12)
        H = lattice(C(huge),groups=(huge,),regularizer=F(3,7)).kernel_quotient()
        self.assertEqual(H.kernel_rank,10**12)
        self.assertEqual(len(H.kernel_basis),1)
        self.assertEqual(H.determinant().evaluate(),1)

    def test_bridge_determinant_and_merge_split(self):
        C = self.C
        a,b,d,e = G("A",2),G("B",1),G("D",2),G("E",3)
        r, delta = F(3,7), F(2,5)
        term = C(a)*C(b)+C(d)*C(e)
        L = lattice(term, regularizer=r)
        added = C(b)*C(d)
        M = lattice(term+added, weights={(b,d):delta}, regularizer=r)
        self.assertEqual((L.kernel_quotient().kernel_rank,M.kernel_quotient().kernel_rank),(2,1))
        H = Matrix(L.constant_gram())
        u = Matrix([int(g in (b,d)) for g in L.groups])
        ratio = (1+delta*b.size*d.size*(u.T*H.inv()*u)[0])
        for g in (b,d):
            ratio *= (M.diagonal[g]/L.diagonal[g])**(g.size-1)
        self.assertEqual(M.determinant().evaluate(),L.determinant().evaluate()*ratio)
        self.assertEqual(lattice(term+added-added,regularizer=r).determinant().evaluate(),
                         L.determinant().evaluate())
        self.assertEqual(lattice(term+added+added,weights={(b,d):delta},regularizer=r).pairs,M.pairs)
        self.assertEqual(lattice(term+added+C(d)*C(b),weights={(b,d):delta},regularizer=r)
                         .pairs[b,d],1+delta)
        odd = lattice(term+added+C(a)*C(d),regularizer=r)
        self.assertEqual(odd.kernel_quotient().kernel_rank,0)
        twins = lattice(C(a,d)*C(b),regularizer=r)
        merged = G("merged",a.size+d.size)
        flat = lattice(C(merged)*C(b),regularizer=r)
        for g in (a,b,d):
            for h in (a,b,d):
                for i in range(g.size):
                    for j in range(h.size):
                        def rename(g,i):
                            return g.at(i) if g == b else merged.at(i+(a.size if g == d else 0))
                        self.assertEqual(twins.entry(g.at(i),h.at(j)),flat.entry(rename(g,i),rename(h,j)))
        self.assertEqual(twins.determinant().evaluate(),flat.determinant().evaluate())
        self.assertEqual(twins.shortest_squared(),flat.shortest_squared())
        changed = lattice(C(a,d)*C(b),weights={(d,b):F(7,5)},regularizer=r)
        self.assertNotEqual(twins.determinant().evaluate(),changed.determinant().evaluate())

    def test_large_signed_group_reference_and_budget(self):
        C = self.C
        groups = [G(s,10**8+i) for i,s in enumerate("ABCDE")]
        edges = [(groups[i],groups[(i+1)%5]) for i in range(5)]
        term = C(edges[0][0])*C(edges[0][1])
        for a,b in edges[1:]:
            term += C(a)*C(b)
        weights = {edge:F(3,2) for edge in edges}
        weights[edges[-1]] = F(1,10**18)
        r = F(1,10**9)
        L = lattice(term,weights=weights,regularizer=r)
        expected = min(min(L.diagonal.values()),
            min(r*sum(g.size*v*v for g,v in zip(groups,vals))+
                sum(a.size*b.size*weights[a,b]*(vals[i]+vals[(i+1)%5])**2
                    for i,(a,b) in enumerate(edges))
                for vals in product((-1,0,1),repeat=5) if any(vals)))
        w = L.shortest_witness()
        self.assertEqual(w.squared,expected)
        self.assertEqual(L.norm_squared(w.vector),expected)
        self.assertGreater(w.search_nodes,0)
        with self.assertRaises(ValueError):
            L.shortest_witness(max_groups=4)
        easy = lattice(term,weights=weights,regularizer=10**10)
        w = easy.shortest_witness(max_groups=1)
        self.assertEqual(w.squared,min(easy.diagonal.values()))
        self.assertEqual(w.method,"support cut bound")
        isolate = G("isolated",10**9)
        mixed = lattice(term,weights=weights,regularizer=r,groups=(*groups,isolate))
        w = mixed.shortest_witness(max_groups=1)
        self.assertEqual(w.squared,r)
        self.assertEqual(w.vector.corrections,{isolate.at(0):1})
        self.assertEqual(w.cuts,())


if __name__ == "__main__":
    unittest.main()
