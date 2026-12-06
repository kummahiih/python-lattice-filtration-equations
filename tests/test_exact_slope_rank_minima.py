"""Independent exact rank minima, strict hull and power comparison controls."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from types import SimpleNamespace
from sympy import Matrix, kronecker_product

from lattice_filtration_equations.advanced_examples import matmul, transpose
from lattice_filtration_equations.dual_examples import pair, rational_filtration
from lattice_filtration_equations.geometric_certificates import _power_product
from lattice_filtration_equations.filtration_length_bounds import LengthLower
from lattice_filtration_equations.crystal_filtration import (
    canonical_small_filtration, canonical_period_filtration,
)
from lattice_filtration_equations.unequal_classification import classify_unequal
from lattice_filtration_equations.equal_classification import classify_equal
from lattice_filtration_equations.parametric import equal_components, collective_components


def rational(x):
    return F(int(x.p),int(x.q))


def exterior_minimum(G,k):
    """Enumerate primitive Pluecker coordinates independently of production code.

    For n<=4, every primitive (n-1)-vector and every primitive 1-vector
    is decomposable; grade 2 in rank 4 has the single Pluecker equation.
    The diagonal of the inverse compound matrix certifies a finite box
    containing every vector at most the smallest coordinate-unit norm.
    """
    n=G.rows
    S=tuple(combinations(range(n),k))
    H=Matrix([[G.extract(a,b).det() for b in S] for a in S])
    m=len(S)
    upper=min(H[i,i] for i in range(m))
    inv=H.inv()
    limits=tuple(isqrt(int(upper*inv[i,i])) for i in range(m))
    if prod(2*d+1 for d in limits)>200_000:
        raise AssertionError("Oracle fixture too large")
    scale=lcm(*(int(x.q) for x in H))
    A=tuple(tuple(int(H[i,j]*scale) for j in range(m)) for i in range(m))
    best=int(upper*scale)
    for x in product(*(range(-d,d+1) for d in limits)):
        if next((v for v in x if v),0)<=0 or gcd(*x)!=1:
            continue
        if n==4 and k==2 and x[0]*x[5]-x[1]*x[4]+x[2]*x[3]:
            continue
        norm=sum(x[i]*A[i][j]*x[j] for i in range(m) for j in range(m))
        best=min(best,norm)
    return F(best,scale)


def all_minima(G):
    return (F(1),*(exterior_minimum(G,k) for k in range(1,G.rows)),
            rational(G.det()))


def hull_oracle(minima):
    """Exhaust every possible vertex set, not the production hull stack."""
    n=len(minima)-1
    valid=[]
    for size in range(n):
        for interior in combinations(range(1,n),size):
            r=(0,*interior,n)
            if any(minima[b]**(c-a)>=minima[a]**(c-b)*minima[c]**(b-a)
                   for a,b,c in zip(r,r[1:],r[2:])):
                continue
            if any(minima[k]**(b-a)<minima[a]**(b-k)*minima[b]**(k-a)
                   for a,b in zip(r,r[1:]) for k in range(a+1,b)):
                continue
            valid.append(r)
    if len(valid)!=1:
        raise AssertionError("Expected unique strict majorant hull")
    return valid[0]


def native(G):
    return tuple(tuple(rational(G[i,j]) for j in range(G.cols)) for i in range(G.rows))


class ExactSlopeRankMinimaTests(unittest.TestCase):
    def test_exact_negative_integer_powers_and_close_values(self):
        self.assertEqual(_power_product(((49,1),(49,-1)),1000),1)
        self.assertIs(type(_power_product(((49,-1),),1000)),F)
        x=2**54
        self.assertLess(_power_product(((x,1),(x+1,-1)),1000),1)
        a,b=LengthLower(1,0,"test",1,49),LengthLower(1,0,"test",1,49)
        self.assertEqual(a.compare_bound(b),0)
        self.assertEqual(LengthLower(1,0,"test",1,x).compare_bound(
                         LengthLower(1,0,"test",1,x+1)),-1)
        for factors in (((1.0,0),),((1,True),),((0,0),),((-2,2),)):
            with self.assertRaises(ValueError):
                _power_product(factors,1000)
        for exponent in (0,-1,True,1.0):
            with self.assertRaises(ValueError):
                LengthLower(1,0,"test",exponent,1)

    def test_matrix_shape_and_dual_pairing(self):
        # The old zip arithmetic silently dropped the second coordinate.
        with self.assertRaises(ValueError):
            matmul(((1,2),(3,)),((1,),(2,)))
        with self.assertRaises(ValueError):
            transpose(((1,2),(3,)))
        with self.assertRaises(ValueError):
            pair((1,2),(0,))
        self.assertEqual(matmul(((1,2),(3,4)),((1,),(2,))),((5,),(11,)))
        self.assertEqual(pair((1,2),(3,4)),11)

    def test_rank_two_and_three_against_exterior_enumeration(self):
        forms=(
            Matrix([[2,1],[1,2]]), Matrix([[5,7],[7,12]]),
            Matrix([[2,1,1],[1,2,1],[1,1,2]]),
            Matrix([[3,-1,-1],[-1,3,-1],[-1,-1,3]]),
            Matrix([[3,1,0],[1,2,1],[0,1,3]]),
            Matrix.diag(1,1,4), Matrix.diag(1,4,9),
        )
        for G in forms:
            n=G.rows
            B=Matrix.eye(n)
            B[0,n-1]=1
            for H in (G,B.T*G*B,G/3):
                with self.subTest(gram=H):
                    expected=all_minima(H)
                    result=canonical_small_filtration(native(H))
                    self.assertTrue(result.verify())
                    self.assertEqual(result.rank_minima,expected)
                    self.assertEqual(result.vertices,hull_oracle(expected))
                    for s in result.stages:
                        self.assertEqual(s.det_squared,expected[s.rank])
                    if n==2:
                        flag=rational_filtration(native(H))
                        self.assertEqual(tuple(s.rank for s in flag),result.vertices)
                    dual=canonical_small_filtration(native(H.inv()))
                    self.assertEqual(dual.rank_minima,tuple(v/expected[-1] for v in reversed(expected)))

    def test_rank_four_tensor_classification_against_all_rank_minima(self):
        H=Matrix([[2,1],[1,2]])
        for a,b,c in ((2,1,2),(4,3,4),(1,0,4),(3,2,4),(1,F(1,3),3),
                      (5,3,5),(5,-3,5)):
            G=kronecker_product(Matrix([[a,b],[b,c]]),H)
            expected=all_minima(G)
            ranks=hull_oracle(expected)
            case=classify_unequal(a,b,c)
            self.assertTrue(case.verify())
            self.assertEqual(case.canonical_ranks,ranks)
            self.assertEqual(tuple(expected[j]/expected[i] for i,j in zip(ranks,ranks[1:])),
                             case.quotient_determinants)
            if a==c:
                self.assertEqual(classify_equal(a,b).canonical_ranks,ranks)

    def test_derived_dual_and_quotient_bounds_against_independent_minima(self):
        from lattice_filtration_equations.transformations import Lattice,identity_matrix,change_basis
        from lattice_filtration_equations.factored_certificates import FactoredForm
        from lattice_filtration_equations.derived_certificates import PolygonProof
        from lattice_filtration_equations.filtration_length_bounds import certify_filtration_lengths
        from lattice_filtration_equations.length_refinement import refine_lengths

        L=Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
        I=identity_matrix(3)
        root=PolygonProof(L,I,(0,1,2,3),
                         (FactoredForm(L,1,1,1,I),FactoredForm(L,2,1,F(1,4),I)))
        change=change_basis(L,((1,1,0),(0,1,1),(0,0,1)),"sheared")
        p=root.transport(change.inverse())
        for proof in (p,p.dual(),p.subquotient(0,2),p.subquotient(1,3),
                      p.dual().subquotient(1,3),p.subquotient(1,2)):
            state=proof.check()
            G=Matrix(state.lattice.gram)
            n=G.rows
            minima=all_minima(G)
            self.assertEqual(state.ranks,hull_oracle(minima))
            self.assertEqual(state.determinants,tuple(minima[k] for k in state.ranks))
            for w in state.bounds:
                self.assertGreaterEqual(minima[w.grade]**w.exponent*w.bound,1)

            # Independent ordinary norm box and rational rank tests, not
            # production SVP, refinement, or incremental elimination.
            upper=max(G[i,i] for i in range(n))
            inv=G.inv()
            limits=tuple(isqrt(int(upper*inv[i,i])) for i in range(n))
            eligible=[]
            for x in product(*(range(-d,d+1) for d in limits)):
                if next((v for v in x if v),0)<=0:
                    continue
                q=rational((Matrix([x])*G*Matrix(x))[0])
                if q<=upper:
                    eligible.append((q,x))
            independent,values=[],[]
            for q,x in sorted(eligible):
                if Matrix(independent+[x]).rank()>len(independent):
                    independent.append(x)
                    values.append(q)
                    if len(values)==n:
                        break
            self.assertEqual(len(values),n)
            c=certify_filtration_lengths(proof)
            for ledger in (c.check(),refine_lengths((c,)).check()):
                for w in ledger.windows:
                    self.assertGreaterEqual(prod(values[w.a:w.j])**w.exponent,w.lower)
                for q,v in zip(values,ledger.intervals):
                    if type(v.lower) is LengthLower:
                        self.assertGreaterEqual(q**v.lower.exponent,v.lower.lower)
                    else:
                        self.assertGreaterEqual(q,v.lower)
                    self.assertLessEqual(q,v.upper)

    def test_forged_rank_minima_and_period_binding(self):
        G=((1,0,0),(0,4,0),(0,0,9))
        r=canonical_small_filtration(G)
        self.assertTrue(r.verify())
        self.assertFalse(replace(r,rank_minima=(1,1,3,36)).verify())
        self.assertFalse(replace(r,stages=r.stages[:-1]).verify())
        self.assertFalse(replace(r,rank_minima=tuple(float(x) for x in r.rank_minima)).verify())
        p=canonical_period_filtration(((1,0),(0,2)))
        q=canonical_period_filtration(((1,0),(0,3)))
        self.assertTrue(p.verify())
        self.assertFalse(replace(p,result=q.result).verify())
        with self.assertRaises(TypeError):
            canonical_small_filtration(((SimpleNamespace(is_Rational=True,p=1,q=1),),))

    def test_parametric_claims_must_use_all_actual_pivots(self):
        f=equal_components()
        self.assertTrue(f.verify_identities())
        bad=replace(f,pivots=f.pivots[:1])
        self.assertFalse(bad.verify_identities())
        with self.assertRaises(ValueError):
            bad.specialize(1,F(1,2))
        case=f.specialize(1,F(1,2))
        self.assertTrue(case.verify())
        self.assertIsNone(case.canonical_ranks)
        # Replacing decreasing true pivots with increasing ones must not
        # certify the noncanonical supplied flag.
        forged=replace(case,pivots=(1,2))
        self.assertFalse(forged.verify())
        with self.assertRaises(ValueError):
            forged.chain()
        collective=collective_components().specialize(1,1,2,0,0,0)
        self.assertTrue(collective.verify())
        self.assertEqual(collective.canonical_ranks,(0,4,6))
        self.assertFalse(replace(collective,pivots=()).verify())

    def test_unequal_family_rejects_missing_component_stage(self):
        strict=classify_unequal(1,0,4)
        self.assertTrue(strict.verify())
        bad=replace(strict,component_stages=(strict.component_stages[0],strict.component_stages[-1]))
        self.assertFalse(bad.verify())
        with self.assertRaises(ValueError):
            bad.diagram()


if __name__=="__main__":
    unittest.main()
