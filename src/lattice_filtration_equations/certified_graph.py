"""CI: graph simplification with checked boundary maps and polygon obligations.

The category operators retain their upstream meaning. Only paths in the
actual frozen graph are interpreted; graph union is not linear map addition.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from collections import deque
from itertools import islice
from .transformations import LatticeMap,TransformationDiagram,identity_matrix,matmul,transpose
from .dual_examples import inverse
from .derived_certificates import PolygonProof,PolygonState,RankBound,subquotient_geometry
from .semantics import context_equal
from .saturation import SaturationResult,saturate


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


@dataclass(frozen=True)
class TypedGraphFrame:
    """Snapshot of the supplied edge assignment and original connector."""
    connector: object
    maps: tuple

    def __post_init__(self):
        if not callable(self.connector):
            raise ValueError("Expected a category connector")
        maps = tuple(islice(self.maps,4097))
        if not maps or len(maps)>4096 or any(type(m) is not LatticeMap for m in maps):
            raise ValueError("Expected 1 through 4096 supplied typed edges")
        d = TransformationDiagram(maps)
        if len(d.nodes)>128:
            raise ValueError("Frame exceeds vertex budget")
        object.__setattr__(self,"maps",tuple(d.maps[k] for k in sorted(d.maps)))

    @classmethod
    def from_diagram(cls,diagram):
        if not isinstance(diagram,TransformationDiagram):
            raise TypeError("Expected a TransformationDiagram")
        return cls(diagram.connector,tuple(diagram.maps.values()))

    def registry(self):
        # Reconstruct a private registry instead of trusting mutable diagram state.
        return TransformationDiagram(self.maps)


@dataclass(frozen=True)
class BoundaryMap:
    start: str
    end: str
    path: tuple
    count: int
    mapping: LatticeMap


@dataclass(frozen=True)
class GraphLedger:
    sinks: tuple
    sources: tuple
    edges: tuple
    dispatch: tuple
    boundary: tuple

    def mapping(self,start,end):
        for item in self.boundary:
            if (item.start,item.end)==(start,end):
                return item.mapping
        raise ValueError("No path between the requested exposed endpoints")


def graph_ledger(frame,term,*,max_compositions=100_000):
    """Check all parallel paths in a finite DAG, then retain boundary maps.

    Upstream sinks are the left/input boundary; sources are the
    right/output boundary. Empty paths at a common vertex are identities.
    Reject literal I, ambiguous labels, cycles and noncommuting internal
    paths, even when they are not visible at the boundary.
    """
    if type(frame) is not TypedGraphFrame:
        raise TypeError("Expected a typed graph frame")
    _budget(max_compositions)
    if term.operator is not frame.connector or term.operations.operator is not frame.connector:
        raise ValueError("Foreign graph connector")
    if term.is_identity():
        raise ValueError("Generic identity does not specify a typed boundary")
    d = frame.registry()
    labels = set(term.sinks)|set(term.sources)
    if any(type(x) is not str or x not in d.nodes for x in labels):
        raise ValueError("Unassigned or nonordinary exposed label")
    edges = set()
    for e in term.operations:
        k = (e.source,e.sink)
        if e.operator is not frame.connector or k not in d.maps:
            raise ValueError("Unassigned frozen edge")
        edges.add(k)
        labels.update(k)
    adj = {v:[] for v in labels}
    indegree = {v:0 for v in labels}
    for a,b in sorted(edges):
        adj[a].append(b)
        indegree[b] += 1
    ready = deque(sorted(v for v in labels if indegree[v]==0))
    order = []
    while ready:
        a = ready.popleft()
        order.append(a)
        for b in adj[a]:
            indegree[b] -= 1
            if indegree[b]==0:
                ready.append(b)
    if len(order)!=len(labels):
        raise ValueError("Cyclic frozen graph")
    boundary = []
    operations = 0
    for start in order:
        reached = {start:(LatticeMap.identity(d.nodes[start]),(start,),1)}
        for a in order:
            if a not in reached:
                continue
            mapping,path,count = reached[a]
            for b in adj[a]:
                operations += 1
                if operations>max_compositions:
                    raise ValueError("Path composition budget exceeded")
                candidate = mapping.then(d.maps[a,b])
                next_path = path+(b,)
                if b in reached:
                    old,old_path,old_count = reached[b]
                    if old!=candidate:
                        raise ValueError("Noncommuting frozen paths")
                    reached[b] = (old,min(old_path,next_path),old_count+count)
                else:
                    reached[b] = (candidate,next_path,count)
        if start in term.sinks:
            for end in sorted(set(term.sources)&reached.keys()):
                m,path,count = reached[end]
                boundary.append(BoundaryMap(start,end,path,count,m))
    dispatch = (term.is_identity(),term.is_zero(),type(term).__name__
                if term.is_identity() or term.is_zero() else None)
    return GraphLedger(tuple(sorted(term.sinks)),tuple(sorted(term.sources)),
                       tuple(sorted(edges)),dispatch,
                       tuple(sorted(boundary,key=lambda x:(x.start,x.end))))


@dataclass(frozen=True)
class PolygonObligation:
    """One explicit proof to transport along a reachable boundary pair.

    quotient_cut=None requires an integral isometry. Otherwise the map
    must be precisely the full-ambient quotient by a supplied flag stage,
    in the projected adapted coordinates, possibly with a name change.
    """
    start: str
    end: str
    proof: PolygonProof
    quotient_cut: int | None = None

    def __post_init__(self):
        if type(self.start) is not str or type(self.end) is not str:
            raise ValueError("Expected ordinary endpoint names")
        if type(self.proof) is not PolygonProof:
            raise TypeError("Expected a replayable PolygonProof")
        if self.quotient_cut is not None and type(self.quotient_cut) is not int:
            raise ValueError("Expected an integer quotient cut")

    def replay(self,ledger,*,max_entries=4096,max_bits=1_000_000):
        m = ledger.mapping(self.start,self.end)
        budget = dict(max_entries=max_entries,max_bits=max_bits)
        p = self.proof
        state = p.check(**budget)
        if state.lattice!=m.source:
            raise ValueError("Proof does not belong to boundary source")
        if self.quotient_cut is None:
            return p.transport(m).check(**budget)
        a,n = self.quotient_cut,state.lattice.rank
        if not 0<a<n or a not in state.ranks:
            raise ValueError("Expected a nonzero proper supplied flag stage")
        g = subquotient_geometry(state.lattice,state.adapted_rows,a,n)
        # B contains row basis vectors; B^T maps adapted columns to ambient.
        direct = matmul(g.quotient.map.matrix,inverse(transpose(state.adapted_rows)))
        if m.matrix!=direct or m.target.gram!=g.lattice.gram:
            raise ValueError("Boundary map is not the specified adapted quotient")
        q = p.subquotient(a,n)
        # Same coordinate basis, potentially a different named target.
        rename = LatticeMap(g.lattice,m.target,identity_matrix(n-a))
        return q.transport(rename).check(**budget)


@dataclass(frozen=True)
class CertifiedGraphRewrite:
    frame: TypedGraphFrame
    solution: SaturationResult
    original_ledger: GraphLedger
    obligations: tuple
    outcomes: tuple

    def verify(self,*,max_compositions=100_000,max_entries=4096,max_bits=1_000_000):
        try:
            if (type(self.frame) is not TypedGraphFrame
                    or type(self.original_ledger) is not GraphLedger
                    or type(self.outcomes) is not tuple
                    or any(type(p) is not PolygonState
                           or type(p.bounds) is not tuple
                           or any(type(w) is not RankBound or type(w.grade) is not int
                                  or type(w.exponent) is not int
                                  or type(w.bound) not in (int,F) for w in p.bounds)
                           or type(p.slack_factor) not in (int,F)
                           or type(p.determinants) is not tuple
                           or any(type(v) not in (int,F) for v in p.determinants)
                           for p in self.outcomes)
                    or type(self.solution) is not SaturationResult or not self.solution.verify()
                    or self.solution.cost>self.solution.original_cost):
                return False
            if not context_equal(self.solution.original,self.solution.expression):
                return False
            before = graph_ledger(self.frame,self.solution.original,max_compositions=max_compositions)
            after = graph_ledger(self.frame,self.solution.expression,max_compositions=max_compositions)
            if (type(self.original_ledger.boundary) is not tuple
                    or any(type(w) is not BoundaryMap or type(w.count) is not int
                           or type(w.mapping) is not LatticeMap for w in self.original_ledger.boundary)
                    or before!=self.original_ledger or before!=after):
                return False
            if type(self.obligations) is not tuple or len(self.obligations)>128 or any(
                    type(o) is not PolygonObligation for o in self.obligations):
                return False
            budget = dict(max_entries=max_entries,max_bits=max_bits)
            left = tuple(o.replay(before,**budget) for o in self.obligations)
            right = tuple(o.replay(after,**budget) for o in self.obligations)
            return left==right==self.outcomes
        except (ValueError,TypeError,ArithmeticError,AttributeError,KeyError):
            return False


def simplify_certified_graph(diagram,term,obligations=(),*,mode="plain",
                             structural=True,max_rounds=3,max_nodes=1000,
                             max_compositions=100_000,max_entries=4096,max_bits=1_000_000):
    """Use the ordinary graph solver, then independently replay typed evidence."""
    frame = TypedGraphFrame.from_diagram(diagram)
    obligations = tuple(islice(obligations,129))
    if len(obligations)>128 or any(type(o) is not PolygonObligation for o in obligations):
        raise ValueError("Invalid or excessive polygon obligations")
    before = graph_ledger(frame,term,max_compositions=max_compositions)
    budget = dict(max_entries=max_entries,max_bits=max_bits)
    outcomes = tuple(o.replay(before,**budget) for o in obligations)
    solution = saturate(term,mode=mode,structural=structural,max_rounds=max_rounds,max_nodes=max_nodes)
    result = CertifiedGraphRewrite(frame,solution,before,obligations,outcomes)
    if not result.verify(max_compositions=max_compositions,**budget):
        raise ArithmeticError("Graph extraction did not preserve typed certificate evidence")
    return result


def worked_example():
    from .transformations import Lattice,change_basis,prefix_quotient
    from .factored_certificates import FactoredForm
    L = Lattice("L",((1,0,0),(0,4,0),(0,0,9)))
    I = identity_matrix(3)
    p = PolygonProof(L,I,(0,1,2,3),
                     (FactoredForm(L,1,40,1,I),FactoredForm(L,2,40,F(1,4),I)))
    b = change_basis(L,((1,1,0),(0,1,0),(0,0,1)),"A").inverse()
    # Quotient in the original flag coordinates, via an intermediate basis.
    q = prefix_quotient(L,1,"Q").map
    direct = q
    via = b.inverse().then(q)
    d = TransformationDiagram((b,via,direct))
    C = d.C
    term = C("L")*C("A")*C("Q")+C("L")*C("Q")
    return simplify_certified_graph(d,term,(PolygonObligation("L","Q",p,1),))


def main():
    c = worked_example()
    print("graph:",c.solution.original,"->",c.solution.expression)
    print("cost:",c.solution.original_cost,"->",c.solution.cost)
    print("paths:",c.original_ledger.boundary[0].count)
    print("quotient polygon:",c.outcomes[0].determinants)
    assert c.verify()


if __name__ == "__main__":
    main()
