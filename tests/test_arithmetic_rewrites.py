"""DSP IV: independent observability, state histories, graph and residue controls."""
from collections import deque
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from unittest import TestCase

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.arithmetic_rewrites import ArithmeticRewrites, PartialTransport
from lattice_filtration_equations.filter_equations import sections
from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.stream_swaps import SwapPath, common_domain


def problem(odds):
    return ArithmeticRewrites(tuple(F(o,o+1) for o in odds))


def integer(m):
    return all(x.is_Integer for x in m)


def observability(poles):
    n = len(poles)
    circ = sections(poles)
    return Matrix([circ.run({"x": (0,)*n}, {f"s{i}.delay": int(i==j) for i in range(n)})
                   [circ.outputs[0]] for j in range(n)]).T


def neighbours(p):
    for i in range(len(p)-1):
        q = list(p)
        q[i],q[i+1] = q[i+1],q[i]
        yield tuple(q)


def ref_distances(p, grid):
    """No suffix polynomials, no swap recurrence, no HNF."""
    source = observability(p.poles)
    good = set()
    for s in permutations(p.start):
        obs = observability(tuple(p.poles[i] for i in s))
        if integer(obs.inv()*source*grid):
            good.add(s)
    d = {p.start: 0}
    todo = deque([p.start])
    while todo:
        u = todo.popleft()
        for v in neighbours(u):
            if v in good and v not in d:
                d[v] = d[u]+1
                todo.append(v)
    return good,d


def positions(path):
    return tuple(next(i for i,(a,b) in enumerate(zip(s,t)) if a!=b)
                 for s,t in zip(path,path[1:]))


class ArithmeticRewriteTests(TestCase):
    def test_isolated_endpoint_and_prime_local(self):
        p = problem((2,3,10))
        grid = p.grid_from_chart((0,F(1,2),F(1,12)))
        t = (2,1,0)
        cert = p.route(t,grid)
        self.assertEqual(cert.path,())
        self.assertTrue(p.verify(t,grid,cert))
        self.assertEqual(ref_distances(p,grid), ({p.start,t},{p.start:0}))
        self.assertIsNone(p.rejection(t,grid))
        cover = p.endpoint_cover(t)
        self.assertEqual(p.endpoint_domain(t), grid)
        self.assertEqual(hermite_normal_form(Matrix.hstack(*(Matrix(r.basis) for r in cover))),grid)
        self.assertEqual(sorted(r.index for r in cover),[50,75])
        self.assertEqual({r.value.denominator for r in cert.boundary},{2,3})
        self.assertFalse(p.verify(t,grid,replace(cert,boundary=cert.boundary[:-1])))
        r = cert.boundary[0]
        self.assertFalse(p.verify(t,grid,replace(cert,boundary=(replace(r,value=F(1)),)+cert.boundary[1:])))
        for prime in (2,3,5,7,11):
            path = p.local_route(t,grid,prime)
            self.assertTrue(path)
            self.assertTrue(all(p.rejection(s,grid,prime) is None for s in path))
            self.assertTrue(p.verify(t,grid,p.route(t,grid,prime=prime),prime=prime))
        peak,path = p.minimum_peak(t,grid)
        self.assertEqual(peak,2)
        self.assertEqual(len(path),4)
        self.assertEqual(p.minimum_peak(t,eye(3))[0],
                         max(lcm(*(F(x).denominator for x in p.transport(s)))
                             for s in p.minimum_peak(t,eye(3))[1]))

    def test_detour_distinct_and_repeated_poles(self):
        for odds in ((2,1,6,3),(2,1,2,1)):
            p = problem(odds)
            grid = p.grid_from_chart((0,0,F(1,2),F(1,4)))
            t = (2,3,0,1)
            cert = p.route(t,grid)
            good,d = ref_distances(p,grid)
            self.assertEqual(dict(cert.distances),d)
            self.assertEqual(len(good),20)
            self.assertEqual(d[t],6)
            self.assertEqual(sum(t.index(i)>t.index(j) for i in p.start for j in p.start if i<j),4)
            self.assertTrue(p.verify(t,grid,cert))
            self.assertFalse(p.verify(t,grid,replace(cert,path=(p.start,t))))
            # Every tested vertex has the exact forced output-state chart.
            for s in permutations(p.start):
                self.assertEqual(p.transport(s),observability(tuple(p.poles[i] for i in s)).inv()
                                 *observability(p.poles))

    def test_braid_domains_and_frontier(self):
        p = problem((2,3,10))
        t = (2,1,0)
        frontier = p.frontier(t)
        self.assertEqual([r.index for r in frontier],[50,75])
        a,b = (Matrix(r.basis) for r in frontier)
        self.assertFalse(integer(a.inv()*b))
        self.assertFalse(integer(b.inv()*a))
        for r in frontier:
            c = Matrix(SwapPath(p.poles,positions(r.path)).domain)
            self.assertTrue(integer(c.inv()*Matrix(r.basis)))
            self.assertTrue(integer(Matrix(r.basis).inv()*c))
        # The S3 hexagon has only two simple paths between opposite vertices.
        # Non-simple paths can only add tests. Enumerate small residue states
        # and verify that the two reported domains really are the two routes.
        left,right = [SwapPath(p.poles,w) for w in ((0,1,0),(1,0,1))]
        for x in product(range(5),repeat=3):
            s = Matrix(x)
            self.assertEqual(any(integer(Matrix(r.basis).inv()*s) for r in frontier),
                             any(integer(Matrix(r.domain).inv()*s) for r in (left,right)))
        p = problem((2,4,3,6))
        a,b = [Matrix(SwapPath(p.poles,w).domain)
               for w in ((0,1,2,1,0),(2,1,0,1,2))]
        self.assertEqual(abs(a.det()),54)
        self.assertEqual(abs(b.det()),54)
        self.assertFalse(integer(a.inv()*b))
        self.assertFalse(integer(b.inv()*a))
        f = p.frontier((3,1,2,0))
        self.assertEqual([(r.index,len(r.path)-1) for r in f],[(54,5),(54,5),(81,7)])
        self.assertEqual(abs(p.endpoint_domain((3,1,2,0)).det()),27)
        cover = p.endpoint_cover((3,1,2,0))
        self.assertEqual(hermite_normal_form(Matrix.hstack(*(Matrix(r.basis) for r in cover))),
                         p.endpoint_domain((3,1,2,0)))
        # All three are inclusion-maximal, even ignoring length.
        for i,r in enumerate(f):
            for j,s in enumerate(f):
                if i != j:
                    self.assertFalse(integer(Matrix(s.basis).inv()*Matrix(r.basis)))

    def test_frontier_exhaustive_fractional_image_oracle(self):
        # Represent the common quotient by fractional *output-reconstructed*
        # observation signatures, not by an HNF or the production chart.
        p = problem((2,4,3,6))
        t = (3,1,2,0)
        orders = list(permutations(p.start))
        oi = {s:i for i,s in enumerate(orders)}
        source = observability(p.poles)
        maps = [observability(tuple(p.poles[i] for i in s)).inv()*source for s in orders]
        stack = Matrix.vstack(*maps)
        d = lcm(*(F(x).denominator for x in stack))
        columns = [tuple(int(d*x)%d for x in stack[:,j]) for j in range(p.n)]
        zero = (0,)*stack.rows

        def add(a,b):
            return tuple((x+y)%d for x,y in zip(a,b))

        signatures = {zero}
        for v in columns:
            cyclic = {zero}
            w = v
            while w not in cyclic:
                cyclic.add(w)
                w = add(w,v)
            signatures = {add(a,b) for a in signatures for b in cyclic}
        signatures = sorted(signatures)
        self.assertEqual((d,len(signatures)),(18,324))
        n = p.n
        good = [sum(1<<j for j,sig in enumerate(signatures) if not any(sig[i*n:(i+1)*n]))
                for i in range(len(orders))]
        adj = [[oi[v] for v in neighbours(s)] for s in orders]
        results = {}
        count = 0

        def dfs(i,used,mask,dist):
            nonlocal count
            if i == oi[t]:
                count += 1
                results[mask] = min(results.get(mask,dist),dist)
                return
            for v in adj[i]:
                if not (used>>v)&1:
                    dfs(v,used|1<<v,mask&good[v],dist+1)

        # Enumerate *all* simple paths (cycle deletion was proved separately).
        dfs(oi[p.start],1<<oi[p.start],good[oi[p.start]],0)
        self.assertEqual((count,len(results)),(2528,7))
        expected = {(m,k) for m,k in results.items()
                    if not any((q!=m or j<k) and m&q==m and j<=k for q,j in results.items())}
        actual = set()
        for r in p.frontier(t):
            mask = good[oi[p.start]]
            for s in r.path:
                mask &= good[oi[s]]
            self.assertEqual(len(signatures)//mask.bit_count(),r.index)
            actual.add((mask,len(r.path)-1))
        self.assertEqual(actual,expected)
        self.assertEqual(len(actual),3)

    def test_canonical_flag_is_not_a_lattice_bijection_invariant(self):
        p = problem((2,3))
        arrow = p.partial((p.start,(1,0)))
        B,H = Matrix(arrow.domain),arrow.range
        self.assertEqual((abs(B.det()),abs(H.det())),(3,2))
        relative = H.inv()*Matrix(arrow.matrix)*B
        self.assertTrue(integer(relative))
        self.assertEqual(abs(relative.det()),1)
        def ranks(b):
            gram = tuple(tuple(map(int,r)) for r in (b.T*b).tolist())
            return [s.rank for s in canonical_filtration(gram)]
        self.assertEqual(ranks(B),[0,1,2])
        self.assertEqual(ranks(H),[0,2])
        self.assertEqual(ranks(Matrix.diag(1,4)),[0,1,2])
        self.assertEqual(ranks(Matrix.diag(2,2)),[0,2])

    def test_partial_composition_and_inverse(self):
        p = problem((2,3,10))
        a = p.partial((p.start,(1,0,2)))
        q = problem((3,2,10))
        b = q.partial((q.start,(0,2,1)))
        r = problem((3,10,2))
        c = r.partial((r.start,(1,0,2)))
        self.assertEqual(a.then(b).then(c),a.then(b.then(c)))
        self.assertEqual(a.then(b).then(c),p.partial((p.start,(1,0,2),(1,2,0),(2,1,0))))
        back = a.then(a.inverse())
        self.assertEqual(Matrix(back.matrix),eye(3))
        self.assertEqual(back.domain,a.domain)
        self.assertNotEqual(back,a.then(PartialTransport(eye(3),eye(3))))
        self.assertEqual(a.inverse().inverse(),a)

    def test_reachable_and_graph_merging_negative_control(self):
        p = ArithmeticRewrites((F(1,3),F(1,2),F(1,5)))
        g = p.reachable_grid(1,integral_history=True)
        self.assertEqual(g,Matrix([10,5,4]))
        t = (2,1,0)
        self.assertEqual(p.transport(t)*g,Matrix([12,6,4]))
        self.assertIsNotNone(p.rejection((1,0,2),g))
        self.assertTrue(p.route(t,g).path)
        source,target = p.equation(p.start),p.equation(t)
        self.assertTrue(context_equal(source.term,target.term))
        self.assertNotEqual(source.gates,target.gates)
        self.assertEqual(source.run({"x": (15,)})[source.outputs[0]],
                         target.run({"x": (15,)})[target.outputs[0]])
        # Arithmetic graph equality is not a gate/state equality.
        self.assertNotEqual(source.run({"x": (15,)})["s0"],target.run({"x": (15,)})["s0"])
        q = ArithmeticRewrites((F(1,11),F(1,9)))
        self.assertIsNotNone(q.rejection((1,0),eye(2)))
        self.assertEqual(q.reachable_grid(1,integral_history=True),Matrix([90,80]))
        self.assertTrue(q.route((1,0),q.reachable_grid(1,integral_history=True)).path)
        self.assertEqual(q.transport((1,0))*Matrix([90,80]),Matrix([88,80]))

    def test_local_sort_all_grid_examples_and_boundary(self):
        for odds in ((2,3,10),(2,4,3,6),(1,1,1)):
            p = problem(odds)
            for s in permutations(p.start):
                for prime in (2,3,5):
                    path = p.local_route(s,eye(p.n),prime)
                    self.assertEqual(path is None,p.rejection(s,eye(p.n),prime) is not None)
                    if path:
                        self.assertTrue(all(p.rejection(v,eye(p.n),prime) is None for v in path))
                        self.assertTrue(all(v in neighbours(u) for u,v in zip(path,path[1:])))
                        self.assertEqual(path[-1],s)
            g = Matrix(common_domain(p.poles))
            self.assertTrue(all(p.rejection(s,g) is None for s in permutations(p.start)))
        p = problem((2,))
        self.assertEqual(p.route((0,),eye(1)).path,((0,),))
        self.assertEqual(p.frontier((0,))[0].index,1)
        with self.assertRaises(ValueError):
            p.route((False,),eye(1))
        with self.assertRaises(ValueError):
            p.route((0,),eye(1),prime=4)
        with self.assertRaises(ValueError):
            p.route((0,),Matrix([[F(1,2)]]))
