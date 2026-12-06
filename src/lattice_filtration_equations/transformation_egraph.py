"""Bounded semantic-class saturation of typed integral maps.

Each class is keyed by the exact typed matrix. Canonical enodes refer
to these class IDs, so congruence is implicit in insertion. Unlike a
generic e-graph, exact map evaluation provides an equality oracle.
This first version uses concrete representative matching (not complete
e-matching) and positive-cost extraction over all interned enodes.
"""
from dataclasses import dataclass
from .symbolic_maps import MapExpr,prove_equal,structural_cost
from .transformation_rules import proposals


@dataclass(frozen=True)
class MapWitness:
    rule: str
    before: MapExpr
    after: MapExpr

    def verify(self):
        try:
            return (type(self.rule) is str and bool(self.rule)
                    and prove_equal(self.before,self.after))
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False


@dataclass(frozen=True)
class MapSolution:
    original: MapExpr
    expression: MapExpr
    objective: str
    enodes: int
    eclasses: int
    rounds: int
    stop_reason: str
    witnesses: tuple

    @property
    def original_cost(self):
        return structural_cost(self.original,self.objective)

    @property
    def cost(self):
        return structural_cost(self.expression,self.objective)

    def verify(self):
        try:
            if (type(self.original) is not MapExpr or type(self.expression) is not MapExpr
                    or type(self.objective) is not str or self.objective not in ("compact","factored")
                    or any(type(x) is not int for x in (self.enodes,self.eclasses,self.rounds))
                    or not 1<=self.eclasses<=self.enodes or self.rounds<0
                    or type(self.stop_reason) is not str
                    or self.stop_reason not in ("round_budget","fixed_point","node_budget")
                    or type(self.witnesses) is not tuple or not self.witnesses
                    or any(type(w) is not MapWitness or not w.verify() for w in self.witnesses)):
                return False
            # The audit log is not a linear derivation, but its final
            # extraction witness must actually name the claimed endpoints.
            return (self.witnesses[-1]==MapWitness("extraction",self.original,self.expression)
                    and prove_equal(self.original,self.expression)
                    and self.cost<=self.original_cost)
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False


class MapBudgetExceeded(Exception):
    pass


class TransformationEGraph:
    def __init__(self,max_nodes=500):
        if type(max_nodes) is not int or max_nodes<1:
            raise ValueError("Expected positive node budget")
        self.max_nodes=max_nodes
        self.classes={}
        self.values=[]
        self.nodes={}
        self.witnesses=[]

    def add(self,expr):
        if type(expr) is not MapExpr:
            raise ValueError("Expected a typed symbolic expression")
        children=tuple(self.add(a) for a in expr.args)
        key=(expr.op,children,expr.leaf,expr.label,expr.lattice)
        if key in self.nodes:
            return self.nodes[key][0]
        if len(self.nodes)>=self.max_nodes:
            raise MapBudgetExceeded("Transformation enode budget exhausted")
        v=expr.value
        if v not in self.classes:
            self.classes[v]=len(self.values)
            self.values.append(v)
        owner=self.classes[v]
        self.nodes[key]=(owner,expr)
        return owner

    def rewrite(self,rule,before,after):
        if not prove_equal(before,after):
            raise AssertionError("Invalid typed map rule: "+rule)
        a,b=self.add(before),self.add(after)
        if a!=b:
            raise AssertionError("Semantic class mismatch")
        if before!=after:
            self.witnesses.append(MapWitness(rule,before,after))
        return a

    def extract_all(self,objective="compact"):
        # Positive costs and acyclic initial syntax imply finite extraction.
        best={}
        changed=True
        while changed:
            changed=False
            for key,(owner,original) in self.nodes.items():
                children=key[1]
                if not all(c in best for c in children):
                    continue
                try:
                    candidate=original.with_args(tuple(best[c][1] for c in children))
                except ValueError:
                    # Inverse has a conservative syntactic admissibility
                    # condition: an equal representative may lack it.
                    continue
                score=structural_cost(candidate,objective)
                if owner not in best or score<best[owner][0]:
                    if candidate.value!=self.values[owner]:
                        raise AssertionError("Congruence extraction changed typed map")
                    best[owner]=(score,candidate)
                    changed=True
        return {owner:expr for owner,(_,expr) in best.items()}

    def extract(self,owner,objective="compact"):
        return self.extract_all(objective)[owner]


def solve_maps(expr,*,objective="compact",max_rounds=4,max_nodes=500):
    """Explore checked local rules and extract a representative.

    Witnesses are concrete checked equalities, not a linear elementary
    proof path. The final extraction gets its own exact equality witness.
    Map evaluation is exact and eager when inserting a new enode; no
    performance improvement over ordinary arithmetic is claimed.
    """
    if type(max_rounds) is not int or max_rounds<0:
        raise ValueError("Expected nonnegative round budget")
    structural_cost(expr,objective)
    graph=TransformationEGraph(max_nodes)
    root=graph.add(expr)
    rounds=0
    stop="round_budget"
    seen=set()
    try:
        for _ in range(max_rounds):
            rounds+=1
            previous=len(graph.nodes)
            best=graph.extract_all(objective)
            work=list(graph.nodes.items())
            # Original representatives AND cheap child substitutions.
            # Root first makes useful top-level rewrites less budget-sensitive.
            work.sort(key=lambda item:item[1][0]!=root)
            for key,(_,original) in work:
                variants=[original]
                if all(c in best for c in key[1]):
                    try:
                        variants.append(original.with_args(tuple(best[c] for c in key[1])))
                    except ValueError:
                        pass
                for term in variants:
                    if term in seen:
                        continue
                    seen.add(term)
                    for rule,after in proposals(term):
                        graph.rewrite(rule,term,after)
            if len(graph.nodes)==previous:
                stop="fixed_point"
                break
    except MapBudgetExceeded:
        stop="node_budget"
    # An inverse node may have only a non-invertible syntactic cheapest
    # child. The input is always a safe fallback, even under budget.
    result=graph.extract_all(objective).get(root,expr)
    if structural_cost(result,objective)>structural_cost(expr,objective):
        result=expr
    witness=MapWitness("extraction",expr,result)
    if not witness.verify():
        raise AssertionError("Invalid extraction")
    return MapSolution(expr,result,objective,len(graph.nodes),len(graph.values),
                       rounds,stop,tuple(graph.witnesses)+(witness,))
