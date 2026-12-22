"""A typed, exact interpretation of category equations as lattice maps.

C,+,*,-,I,O still construct graphs using the upstream library. An edge
is assigned one integral matrix between named Euclidean lattices.
Multiplication of category terms is NOT matrix multiplication: the
composition of a specified path is a separate, checked interpretation.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from types import MappingProxyType
from collections import deque
from functools import reduce
from operator import mul, add
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from category_equations import Category, from_operator
from .advanced_examples import matmul, transpose, projected_gram, projection
from .dual_examples import _rational_matrix, determinant, inverse
from .semantics import context_equal


def identity_matrix(n):
    return tuple(tuple(F(i==j) for j in range(n)) for i in range(n))


def exact_matrix(matrix, rows, columns):
    m=tuple(tuple(row) for row in matrix)
    if len(m)!=rows or any(len(row)!=columns for row in m):
        raise ValueError("Matrix shape does not match domain and codomain")
    if any(type(x) not in (int,F) for row in m for x in row):
        raise ValueError("Expected exact integers or Fractions")
    return tuple(tuple(native_fraction(x) for x in row) for row in m)


@dataclass(frozen=True)
class Lattice:
    """A named positive-rank Euclidean lattice in a specified basis."""
    name: str
    gram: tuple

    def __post_init__(self):
        if type(self.name) is not str or not self.name:
            raise ValueError("Expected a nonempty lattice name")
        g=_rational_matrix(self.gram)
        n=len(g)
        if any(g[i][j]!=g[j][i] for i in range(n) for j in range(n)):
            raise ValueError("Gram must be symmetric")
        if any(determinant(tuple(row[:i] for row in g[:i]))<=0 for i in range(1,n+1)):
            raise ValueError("Gram must be positive definite")
        object.__setattr__(self,"gram",g)

    @property
    def rank(self):
        return len(self.gram)

    @property
    def det_squared(self):
        return determinant(self.gram)

    def dual(self,name=None):
        return Lattice(name if name is not None else self.name+"d",inverse(self.gram))


@dataclass(frozen=True)
class LatticeMap:
    """Integral coefficient-column map; the metric need not be preserved."""
    source: Lattice
    target: Lattice
    matrix: tuple

    def __post_init__(self):
        if type(self.source) is not Lattice or type(self.target) is not Lattice:
            raise ValueError("Expected validated Lattice endpoints")
        a=exact_matrix(self.matrix,self.target.rank,self.source.rank)
        if any(x.denominator!=1 for row in a for x in row):
            raise ValueError("Map does not send integral coefficients to integral coefficients")
        object.__setattr__(self,"matrix",a)

    @classmethod
    def identity(cls,lattice):
        return cls(lattice,lattice,identity_matrix(lattice.rank))

    def then(self,other):
        """First self, then other: the matrix is other.matrix * self.matrix."""
        if self.target!=other.source:
            raise ValueError("Cannot compose maps with different intermediate objects")
        return LatticeMap(self.source,other.target,matmul(other.matrix,self.matrix))

    def pullback(self):
        return matmul(transpose(self.matrix),matmul(self.target.gram,self.matrix))

    @property
    def is_isometric_embedding(self):
        return self.pullback()==self.source.gram

    @property
    def is_isometric_isomorphism(self):
        return (self.source.rank==self.target.rank and
                abs(determinant(self.matrix))==1 and self.is_isometric_embedding)

    def inverse(self):
        if self.source.rank!=self.target.rank or abs(determinant(self.matrix))!=1:
            raise ValueError("Not a unimodular lattice isomorphism")
        return LatticeMap(self.target,self.source,inverse(self.matrix))

    def dual(self):
        """Algebraic dual map in dual bases, not the metric adjoint."""
        return LatticeMap(self.target.dual(),self.source.dual(),transpose(self.matrix))


def change_basis(lattice, columns, name):
    """Return adapted->original coordinate isometry for a unimodular B."""
    b=exact_matrix(columns,lattice.rank,lattice.rank)
    if any(x.denominator!=1 for row in b for x in row) or abs(determinant(b))!=1:
        raise ValueError("Expected a unimodular integral basis change")
    adapted=Lattice(name,matmul(transpose(b),matmul(lattice.gram,b)))
    return LatticeMap(adapted,lattice,b)


def prefix_inclusion(lattice,k,name):
    """The first k generators, with their restricted metric."""
    n=lattice.rank
    if type(k) is not int or not 0<k<=n:
        raise ValueError("Expected a positive prefix rank")
    sub=Lattice(name,tuple(row[:k] for row in lattice.gram[:k]))
    return LatticeMap(sub,lattice,tuple(row[:k] for row in identity_matrix(n)))


@dataclass(frozen=True)
class Quotient:
    """Integral quotient coordinates plus a rational orthogonal lift."""
    map: LatticeMap
    lift: tuple
    projector: tuple

    def verify(self):
        try:
            q=self.map
            if type(q) is not LatticeMap or q.target.rank > q.source.rank:
                return False
            n,m=q.source.rank,q.target.rank
            if any(type(x) is not tuple or any(type(row) is not tuple for row in x)
                   for x in (self.lift,self.projector)):
                return False
            a=exact_matrix(self.lift,n,m)
            p=exact_matrix(self.projector,n,n)
            # A rational right inverse alone proves only rational surjectivity.
            # The integer quotient must have every Smith invariant equal to 1.
            smith=smith_normal_form(Matrix([[int(x) for x in row] for row in q.matrix]),
                                    domain=ZZ)
            if any(abs(smith[i,i]) != 1 for i in range(m)):
                return False
            g=q.source.gram
            return (matmul(q.matrix,a)==identity_matrix(m)
                    and matmul(a,q.matrix)==p
                    and matmul(p,p)==p
                    and matmul(transpose(p),g)==matmul(g,p)
                    and matmul(transpose(a),matmul(g,a))==q.target.gram
                    and matmul(q.matrix,p)==q.matrix)
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False


def prefix_quotient(lattice,k,name):
    """Quotient by a saturated coordinate prefix; rank zero excluded.

    Coordinates of a quotient lattice vector are its remaining integral
    coefficients. The orthogonal representative in the original ambient
    rational space is generally not integral; it is NOT a LatticeMap.
    """
    n=lattice.rank
    if type(k) is not int or not 0<k<n:
        raise ValueError("Expected a nonzero proper prefix")
    q=Lattice(name,projected_gram(lattice.gram,k))
    mapping=LatticeMap(lattice,q,identity_matrix(n)[k:])
    p=projection(lattice.gram,k)
    lift=tuple(row[k:] for row in p)
    result=Quotient(mapping,lift,p)
    if not result.verify():
        raise AssertionError("Quotient projection certificate failed")
    return result


def map_sum(*maps):
    """Pointwise linear sum with common typed endpoints (not graph +)."""
    if not maps:
        raise ValueError("Expected at least one map")
    first=maps[0]
    if any((m.source,m.target)!=(first.source,first.target) for m in maps):
        raise ValueError("Map sum requires identical domain and codomain")
    a=tuple(tuple(sum(m.matrix[i][j] for m in maps)
                  for j in range(first.source.rank)) for i in range(first.target.rank))
    return LatticeMap(first.source,first.target,a)


@dataclass(frozen=True)
class PathIdentity:
    left: tuple
    right: tuple
    left_map: LatticeMap
    right_map: LatticeMap
    left_edges: tuple = ()
    right_edges: tuple = ()

    def verify(self, diagram=None):
        """Replay the supplied edge witnesses, optionally against a fixed diagram.

        A bare equality of composite matrices is not evidence that the
        named paths have those composites.
        """
        try:
            # A single label/edge registry must apply to BOTH paths,
            # even when the caller does not supply an external diagram.
            nodes,assigned = {},{}
            def register(obj):
                if obj.name in nodes and nodes[obj.name]!=obj:
                    return False
                if diagram is not None and diagram.nodes.get(obj.name)!=obj:
                    return False
                nodes[obj.name]=obj
                return True

            def replay(labels, edges, claimed):
                if (type(labels) is not tuple or not labels
                        or any(type(v) is not str or not v for v in labels)
                        or type(edges) is not tuple or len(edges)!=len(labels)-1
                        or type(claimed) is not LatticeMap
                        or (claimed.source.name,claimed.target.name)!=(labels[0],labels[-1])):
                    return False
                if not register(claimed.source) or not register(claimed.target):
                    return False
                value=LatticeMap.identity(claimed.source)
                for a,b,m in zip(labels,labels[1:],edges):
                    if (type(m) is not LatticeMap
                            or (m.source.name,m.target.name)!=(a,b)):
                        return False
                    if (not register(m.source) or not register(m.target)
                            or ((a,b) in assigned and assigned[a,b]!=m)
                            or (diagram is not None and diagram.maps.get((a,b))!=m)):
                        return False
                    assigned[a,b]=m
                    value=value.then(m)
                return (value==claimed and (diagram is None
                        or diagram.path(*labels)==claimed))
            return (replay(self.left,self.left_edges,self.left_map)
                    and replay(self.right,self.right_edges,self.right_map)
                    and self.left_map==self.right_map)
        except (ValueError,TypeError,AttributeError,IndexError,KeyError,ArithmeticError):
            return False


class TransformationDiagram:
    """Finite typed graph with a fixed, immutable edge-map assignment.

    Parallel distinct matrices on the same pair are rejected, rather
    than silently collapsed by the upstream graph algebra. Use distinct
    intermediate labels to represent competing paths. The diagram does
    not assert commutativity until check_commutes succeeds.
    """
    def __init__(self,maps):
        nodes={}
        edges={}
        for m in maps:
            if type(m) is not LatticeMap:
                raise TypeError("Expected actual integral lattice maps")
            for obj in (m.source,m.target):
                if obj.name in nodes and nodes[obj.name]!=obj:
                    raise ValueError("Conflicting metric for lattice label")
                nodes[obj.name]=obj
            key=(m.source.name,m.target.name)
            if key in edges and edges[key]!=m:
                raise ValueError("Distinct parallel maps require distinct labels")
            edges[key]=m
        if not nodes:
            raise ValueError("Expected at least one map")
        self.nodes=MappingProxyType(nodes)
        self.maps=MappingProxyType(edges)
        self.connector=lambda a,b: None
        self.I,self.O,self.C=from_operator(self.connector)

    def check_term(self,term):
        """Check connector identity before interpreting labels and frozen edges."""
        return (isinstance(term,Category) and term.operator is self.connector
                and term.operations.operator is self.connector
                and (term.sinks|term.sources)<=self.nodes.keys()
                and all(e.operator is self.connector and (e.source,e.sink) in self.maps
                        for e in term.operations))

    def path(self,*labels):
        if not labels or any(label not in self.nodes for label in labels):
            raise ValueError("Unknown or empty path")
        if any((a,b) not in self.maps for a,b in zip(labels,labels[1:])):
            raise ValueError("Missing edge map")
        return reduce(lambda f,e:f.then(self.maps[e]),zip(labels,labels[1:]),
                      LatticeMap.identity(self.nodes[labels[0]]))

    def prove_paths(self,left,right):
        left,right=tuple(left),tuple(right)
        return PathIdentity(left,right,self.path(*left),self.path(*right),
                            tuple(self.maps[a,b] for a,b in zip(left,left[1:])),
                            tuple(self.maps[a,b] for a,b in zip(right,right[1:])))

    def check_commutes(self,term):
        """All parallel directed paths in a finite DAG have equal matrices.

        Topological dynamic programming retains one composite for each
        reachable pair and compares alternatives; it does not enumerate
        exponentially many paths. Cyclic diagrams are outside this check.
        """
        if not self.check_term(term):
            return False
        edges={(e.source,e.sink) for e in term.operations}
        adj={v:[] for v in self.nodes}
        indegree={v:0 for v in self.nodes}
        for a,b in sorted(edges):
            adj[a].append(b)
            indegree[b]+=1
        ready=deque(v for v in self.nodes if indegree[v]==0)
        order=[]
        while ready:
            a=ready.popleft()
            order.append(a)
            for b in adj[a]:
                indegree[b]-=1
                if indegree[b]==0:
                    ready.append(b)
        if len(order)!=len(self.nodes):
            return False
        for start in order:
            reached={start:LatticeMap.identity(self.nodes[start])}
            for a in order:
                if a not in reached:
                    continue
                for b in adj[a]:
                    candidate=reached[a].then(self.maps[a,b])
                    if b in reached and reached[b]!=candidate:
                        return False
                    reached[b]=candidate
        return True

    def verify_rewrite(self,before,after):
        """Preserve graph interfaces AND its typed, commuting interpretation."""
        return (self.check_term(before) and self.check_term(after)
                and context_equal(before,after)
                and self.check_commutes(before) and self.check_commutes(after))

    def dual(self):
        return TransformationDiagram(m.dual() for m in self.maps.values())


@dataclass(frozen=True)
class AdaptedQuotientExample:
    basis_change: LatticeMap
    quotient: Quotient
    direct: LatticeMap
    ambient_lift: tuple
    ambient_projector: tuple
    diagram: TransformationDiagram
    expanded: object
    compact: object
    identity: PathIdentity

    def verify(self):
        b=self.basis_change
        q=self.quotient
        g=b.target.gram
        a,p=self.ambient_lift,self.ambient_projector
        return (b.is_isometric_isomorphism and q.verify()
                and self.identity.verify(self.diagram)
                and self.direct==b.inverse().then(q.map)
                and self.diagram.verify_rewrite(self.expanded,self.compact)
                and matmul(self.direct.matrix,a)==identity_matrix(q.map.target.rank)
                and matmul(a,self.direct.matrix)==p
                and matmul(p,p)==p
                and matmul(transpose(p),g)==matmul(g,p)
                and matmul(transpose(a),matmul(g,a))==q.map.target.gram)


def adapted_quotient_example():
    """Automatically discovered collective line, change of basis and quotient."""
    from .collective import UNPAIRED_G,discover_unpaired_flag
    r=discover_unpaired_flag(UNPAIRED_G)
    if not r.found or r.certificate.ranks!=(0,1,3):
        raise AssertionError("Expected the discovered rank-one stage")
    original=Lattice("L",UNPAIRED_G)
    b=change_basis(original,transpose(r.certificate.basis),"A")
    q=prefix_quotient(b.source,1,"Q")
    direct=b.inverse().then(q.map)
    lift=matmul(b.matrix,q.lift)
    p=matmul(lift,direct.matrix)
    d=TransformationDiagram((b.inverse(),q.map,direct))
    C,I=d.C,d.I
    expanded=C("L")*C("A")*C("Q")+C("L")*C("Q")
    compact=C("L")*(C("A")+I)*C("Q")
    result=AdaptedQuotientExample(b,q,direct,lift,p,d,expanded,compact,
                                  d.prove_paths(("L","A","Q"),("L","Q")))
    if not result.verify():
        raise AssertionError("Adapted quotient diagram failed")
    return result


@dataclass(frozen=True)
class MetricCancellationExample:
    terms: tuple
    sum: LatticeMap
    basis_change: LatticeMap
    inclusion: LatticeMap
    metric: object
    diagram: TransformationDiagram
    expanded: object
    compact: object

    def verify(self):
        return (map_sum(*self.terms)==self.sum
                and self.sum==self.inclusion.then(self.basis_change)
                and self.sum.is_isometric_embedding
                and self.sum.pullback()==self.metric.gram
                and self.diagram.verify_rewrite(self.expanded,self.compact)
                and self.diagram.prove_paths(("W","A","L"),("W","L")).verify())


def metric_cancellation_example():
    """The collective rank-two sublattice as a sum of three typed maps."""
    from .collective import COLLECTIVE_K,collective_example
    from .coupled_examples import block_gram
    _,r,metric=collective_example()
    lattice=Lattice("L",block_gram(COLLECTIVE_K))
    b=change_basis(lattice,transpose(r.certificate.basis),"A")
    inclusion=prefix_inclusion(b.source,2,"W")
    w=inclusion.source
    terms=tuple(LatticeMap(w,lattice,tuple(tuple(int(i==2*k+j) for j in range(2))
                                        for i in range(6))) for k in range(3))
    total=map_sum(*terms)
    d=TransformationDiagram((inclusion,b,total))
    C,I=d.C,d.I
    expanded=C("W")*C("A")*C("L")+C("W")*C("L")
    compact=C("W")*(C("A")+I)*C("L")
    result=MetricCancellationExample(terms,total,b,inclusion,metric,d,expanded,compact)
    if not result.verify():
        raise AssertionError("Collective metric diagram failed")
    return result


def noncommuting_example():
    """A valid graph factorization need not describe commuting maps."""
    a,b,c=(Lattice(x,((1,),)) for x in ("X","Y","Z"))
    d=TransformationDiagram((LatticeMap(a,b,((2,),)),
                             LatticeMap(b,c,((3,),)),
                             LatticeMap(a,c,((5,),))))
    expanded=d.C("X")*d.C("Y")*d.C("Z")+d.C("X")*d.C("Z")
    compact=d.C("X")*(d.C("Y")+d.I)*d.C("Z")
    return d,expanded,compact


def main():
    from .saturation import saturate
    from .egraph import expression_cost
    for name,e in (("adapted quotient",adapted_quotient_example()),
                   ("collective metric cancellation",metric_cancellation_example())):
        print(name)
        print("expanded:",e.expanded)
        print("compact:",e.compact)
        print("verified:",e.verify())
        for mode in ("plain","intersection","lattice"):
            r=saturate(e.expanded,mode=mode,structural=True,max_rounds=3,max_nodes=1000)
            assert r.verify() and e.diagram.verify_rewrite(e.expanded,r.expression)
            print(mode,r.original_cost,"->",r.cost,r.expression)
    q=adapted_quotient_example()
    d=q.diagram.dual()
    term=d.C("Qd")*(d.C("Ad")+d.I)*d.C("Ld")
    print("dual:",term,"commutes",d.check_commutes(term))
    print("ambient quotient projector:",q.ambient_projector)
    d,a,b=noncommuting_example()
    print("counterexample: graph equal",context_equal(a,b),"commutes",d.check_commutes(b))


if __name__=="__main__":
    main()
