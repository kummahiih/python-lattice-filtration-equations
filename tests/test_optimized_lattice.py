"""Dense independent exact matrix controls, not scored proof inputs."""
from fractions import Fraction
import unittest

from sympy import Matrix, Rational, eye, zeros
from lattice_filtration_equations.factored_lattice import (
    cases, WeightedGraph, conventional_entry,
)
from lattice_filtration_equations.optimized_lattice import (
    elimination_summary, quotient_in_stages,
)


def dense_gram(f):
    a = zeros(2*f.n,2*f.n+1)
    for i in range(f.n):
        a[2*i,i] = a[2*i+1,i] = 1
        if f.kind == "S":
            a[2*i,f.n+i] = 1
            a[2*i+1,f.n+i] = f.t
    if f.kind == "B":
        a[1,2*f.n] = a[2,2*f.n] = 1
    return a*a.T + Rational(f.rho.numerator,f.rho.denominator)*eye(2*f.n)


def dense_project(g, eliminated):
    r = list(range(g.rows))
    surv = [j for j in r if j not in eliminated]
    u = eye(g.rows)[:,list(eliminated)]
    v = eye(g.rows)[:,surv]
    proj = v-u*(u.T*g*u).inv()*u.T*g*v
    return proj.T*g*proj, {v:i for i,v in enumerate(surv)}


def rows_of(m, indices):
    return tuple(tuple(Fraction(m[i,j]) for j in indices) for i in indices)


class TestOptimizedLattice(unittest.TestCase):
    def test_exact_oracles_all_families_ranks_and_metrics(self):
        for n in (2,3,7):
            for rho in (1,Fraction(2,3)):
                for f in cases(n,rho):
                    s = elimination_summary(f)
                    self.assertEqual(s,elimination_summary(f,graph=True))
                    self.assertEqual(s["rank"],2*n)
                    self.assertEqual(s["quotient_rank"],2*n-1)
                    g = dense_gram(f)
                    self.assertEqual(s["determinant"], g.det())
                    self.assertEqual(s["covolume_squared"], g.det())
                    self.assertEqual(s["dual_determinant"], g.inv().det())
                    for eliminated,selected,k in (((1,),(0,2),"one"),((1,2),(0,3),"two")):
                        q, adjust = dense_project(g,eliminated)
                        indices = [adjust[j] for j in selected]
                        self.assertEqual(s[f"local_{k}"], rows_of(q,indices))
                        self.assertEqual(s[f"local_{k}_det"],q.extract(indices,indices).det())
                        self.assertEqual(s[f"full_{k}_det"],q.det())

    def test_order_and_signed_fill_controls(self):
        for f in cases(4):
            for metric in (WeightedGraph.from_family(f).entry,
                           lambda i,j:conventional_entry(f,i,j)):
                m,p = quotient_in_stages(metric,(1,2),(0,3))
                r,q = quotient_in_stages(metric,(2,1),(0,3))
                self.assertEqual(m,r)
                self.assertEqual(p[0]*p[1],q[0]*q[1])
                self.assertEqual(metric(0,3),0)
                if f.kind == "B":
                    self.assertGreater(m[0][1],0)
                    self.assertLess(elimination_summary(f)["local_one"][0][1],0)
                else:
                    self.assertEqual(m[0][1],0)
            if (f.kind,f.t)==("S",-1):
                self.assertEqual(elimination_summary(f)["local_two"],
                                 ((Fraction(3),Fraction(0)),(Fraction(0),Fraction(3))))
