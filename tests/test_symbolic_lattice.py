"""Independent explicit pair-feature and projected Gram controls."""
import unittest
from fractions import Fraction as F
from itertools import product
from category_equations import from_operator
from lattice_filtration_equations.symbolic_lattice import GeneratorGroup as G, SymbolicLattice
from sympy import Matrix


class SymbolicTests(unittest.TestCase):
    def setUp(self):
        _,_,self.C = from_operator(lambda a,b: None)

    def check_explicit(self,L):
        rows = [g.at(i) for g in L.groups for i in range(g.size)]
        n = len(rows)
        gram = [[L.regularizer*int(i==j) for j in range(n)] for i in range(n)]
        for a,b,w in L.edges:
            for i,j in product(range(a.size),range(b.size)):
                u,v = rows.index(a.at(i)),rows.index(b.at(j))
                for k,l in product((u,v),repeat=2):
                    gram[k][l] += w
        self.assertEqual(L.determinant().expand(),Matrix(gram).det())
        for i,j in product(range(n),repeat=2):
            self.assertEqual(L.entry(rows[i],rows[j]),gram[i][j])
        return rows,Matrix(gram)

    def test_bipartite(self):
        for p,q in ((1,1),(1,3),(3,1),(2,3),(2,2)):
            for m,r in ((3,1),(F(2,3),F(5,7)),(1,10)):
                a,b = G("A",p),G("B",q)
                L = SymbolicLattice(self.C(a)*self.C(b),weight=m,regularizer=r)
                rows,M = self.check_explicit(L)
                Q = L.quotient()
                v = Matrix([1]*p+[-1]*q)
                projected = M-M*v*v.T*M/(v.T*M*v)[0]
                self.assertEqual(Q.line_squared,(v.T*M*v)[0])
                line = L.signed_line()
                self.assertTrue(L.cancels(line))
                self.assertEqual(L.norm_squared(line),Q.line_squared)
                self.assertEqual(L.pairing(line,{a.at(0):1}),r)
                self.assertEqual(Q.norm_squared(line),0)
                self.assertEqual(L.cut_shortest_squared(),L.shortest_squared())
                self.assertEqual(Q.cut_shortest_squared(),Q.shortest_squared())
                self.assertEqual(Q.determinant().expand(),projected[1:,1:].det())
                self.assertEqual(L.bipartite_determinant().expand(),M.det())
                for i,j in product(range(p+q),repeat=2):
                    self.assertEqual(Q.entry(rows[i],rows[j]),projected[i,j])
                # Bounded regression; the chapter proves the unbounded result.
                vectors = [Matrix(x) for x in product(range(-1,2),repeat=p+q) if any(x)]
                self.assertEqual(L.shortest_squared(),min((x.T*M*x)[0] for x in vectors))
                energies = [(x.T*projected*x)[0] for x in vectors]
                self.assertEqual(Q.shortest_squared(),min(e for e in energies if e))

    def test_reuse_and_controls(self):
        C = self.C
        a,b,d,e = G("A",2),G("B",3),G("D",1),G("E",2)
        term = C(a)*C(b)+C(b)*C(d)
        L = SymbolicLattice(term)
        self.check_explicit(L)
        self.assertEqual(L.complete_bipartite(),(3,3,1))
        merged = C(a,d)*C(b)
        self.assertNotEqual(term,merged)
        M = SymbolicLattice(merged)
        rows = [g.at(i) for g in L.groups for i in range(g.size)]
        for i,j in product(rows,repeat=2):
            self.assertEqual(L.entry(i,j),M.entry(i,j))
        self.assertEqual(L.logical_features,9)
        self.assertEqual(SymbolicLattice(term+term).edges,L.edges)
        R = SymbolicLattice(C(a,b)*C(d,e))
        self.check_explicit(R)
        self.assertEqual(R.complete_bipartite(),(5,3,1))
        removed = SymbolicLattice(C(a,b)*C(d,e)-C(a)*C(e))
        self.check_explicit(removed)
        self.assertEqual(removed.entry(a.at(0),e.at(0)),0)
        self.assertEqual(removed.entry(a.at(0),a.at(0)),2)
        with self.assertRaises(ValueError):
            removed.shortest_squared()
        self.assertGreater(removed.cut_shortest_squared(),0)
        self.assertEqual(L.pairing({a.at(0):1,a.at(1):-1},{b.at(0):1}),0)
        self.assertEqual(L.restrict([a.at(0)]).entry(a.at(0),a.at(0)),4)
        self.assertEqual(L.quotient().entry(a.at(0),a.at(1)),F(-1,6))
        for bad in (C(a)*C(a),C(a)*C(G("A",3)),C("ordinary")*C(b)):
            with self.assertRaises(ValueError):
                SymbolicLattice(bad)
        bridge = SymbolicLattice(term+C(a)*C(d))
        self.check_explicit(bridge)
        with self.assertRaises(ValueError):
            bridge.quotient()
        broken = SymbolicLattice(term+C(a)*C(b),weights={(b,d):2})
        self.check_explicit(broken)
        with self.assertRaises(ValueError):
            broken.shortest_squared()
        disconnected = SymbolicLattice(C(a)*C(b),groups=[d])
        self.check_explicit(disconnected)
        with self.assertRaises(ValueError):
            disconnected.quotient()
        self.assertNotEqual(C(a)*C(b),C(b)*C(a))
        reverse = SymbolicLattice(C(a)*C(b)+C(b)*C(a))
        self.assertEqual(reverse.entry(a.at(0),b.at(0)),2)
        # Z^2 is not its zero-sum + constant sublattice: index two.
        self.assertEqual(abs(Matrix([[1,1],[-1,1]]).det()),2)

    def test_group_cut_minimum(self):
        C = self.C
        a,b,d,e = [G(name,2) for name in "ABDE"]
        L = SymbolicLattice(C(a)*C(b)+C(b)*C(d)+C(d)*C(e),
                            weights={(a,b):10,(b,d):F(1,10),(d,e):10})
        rows,M = self.check_explicit(L)
        Q = L.quotient()
        v = Matrix([1,1,-1,-1,1,1,-1,-1])
        P = M-M*v*v.T*M/(v.T*M*v)[0]
        vals = [Matrix([s*int(i in chosen) for i,s in enumerate(v)])
                for mask in range(1,1<<len(rows))
                for chosen in [{i for i in range(len(rows)) if mask&(1<<i)}]]
        self.assertEqual(L.cut_shortest_squared(),F(22,5))
        self.assertEqual(Q.cut_shortest_squared(),F(12,5))
        self.assertEqual(L.cut_shortest_squared(),min((x.T*M*x)[0] for x in vals))
        energies = [(x.T*P*x)[0] for x in vals]
        self.assertEqual(Q.cut_shortest_squared(),min(x for x in energies if x))
        with self.assertRaises(ValueError):
            L.cut_shortest_squared(max_groups=3)

    def test_huge(self):
        a,b = G("A",10**6),G("B",10**6)
        L = SymbolicLattice(self.C(a)*self.C(b))
        self.assertEqual(L.rank,2*10**6)
        self.assertEqual(L.logical_features,10**12)
        self.assertEqual(L.storage_counts,{"groups":2,"directed_blocks":1,
            "diagonal_entries":2,"neighbor_entries":2,
            "materialized_generators":0,"materialized_pair_features":0})
        self.assertEqual(L.quotient().line.support_size,L.rank)
        self.assertEqual(L.norm_squared(L.signed_line()),2*10**6)
        self.assertEqual(L.quotient().norm_squared(L.signed_line()),0)
        self.assertEqual(L.shortest_squared(),1000001)
        self.assertEqual(len(L.bipartite_determinant().factors),4)
        self.assertEqual(L.quotient().entry(a.at(0),a.at(1)),F(-1,2000000))


if __name__ == "__main__":
    unittest.main()
