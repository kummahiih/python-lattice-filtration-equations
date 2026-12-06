"""Small proof-checked e-graph for the upstream category algebra.

An e-node is an operator with e-class children, or a set of ordinary atoms.
Graph equality is used to validate unions, never as the hash-consing key.
"""
from dataclasses import dataclass
from typing import Any

from category_equations import Adder, Category, CategoryOperations, Identity, Zero, from_operator
from category_equations.term import MediateTerm
from .semantics import context_equal, check_atom


class NodeBudgetExceeded(RuntimeError):
    """The cumulative number of inserted e-nodes reached the configured cap."""


@dataclass(frozen=True)
class ENode:
    op: str
    children: tuple[int, ...] = ()
    atoms: frozenset = frozenset()


@dataclass(frozen=True)
class RewriteWitness:
    rule: str
    before: Any
    after: Any

    def verify(self):
        try:
            return (type(self.rule) is str and bool(self.rule)
                    and isinstance(self.before,Category) and isinstance(self.after,Category)
                    and context_equal(self.before,self.after))
        except (ValueError,TypeError,AttributeError):
            return False


@dataclass(frozen=True)
class Extraction:
    expression: Any
    cost: int


class EGraph:
    """Hash-consed nodes, union-find classes and congruence rebuilding.

    Supports upstream C, I, O, +, * and - with one connector. The
    contextual key includes the special literal dispatch and boundary sets;
    graph equality alone does not justify substituting literal I or O.
    """
    def __init__(self, connector, max_nodes=2000):
        if type(max_nodes) is not int or max_nodes < 1:
            raise ValueError("max_nodes must be a positive integer")
        self.connector = connector
        self.I, self.O, self.C = from_operator(connector)
        self.max_nodes = max_nodes
        self.created = 0
        self._parent = []
        self._representatives = []
        self._nodes = {}
        self.witnesses = []

    def find(self, i):
        if not 0 <= i < len(self._parent):
            raise IndexError("Unknown e-class")
        while self._parent[i] != i:
            self._parent[i] = self._parent[self._parent[i]]
            i = self._parent[i]
        return i

    def representative(self, i):
        return self._representatives[self.find(i)]

    @property
    def node_count(self):
        return len(self._nodes)

    @property
    def class_count(self):
        return sum(i == p for i, p in enumerate(self._parent))

    def _canonical(self, node):
        return ENode(node.op, tuple(self.find(c) for c in node.children), node.atoms)

    def _insert(self, node, witness):
        node = self._canonical(node)
        if node in self._nodes:
            result = self.find(self._nodes[node])
            if not context_equal(witness, self.representative(result)):
                raise AssertionError("Hash-consed node has incompatible semantics")
            return result
        if self.created >= self.max_nodes:
            raise NodeBudgetExceeded("e-node budget exhausted")
        i = len(self._parent)
        self._parent.append(i)
        self._representatives.append(witness)
        self._nodes[node] = i
        self.created += 1
        return i

    def add(self, term):
        """Recursively intern an expression without using printed strings."""
        if not isinstance(term, Category) or term.operator is not self.connector:
            raise ValueError("Expected a category term with the e-graph connector")
        if type(term) in (Identity, Zero):
            node = ENode("I" if type(term) is Identity else "O")
            if not context_equal(term, self.make_term(node)):
                raise ValueError("Literal semantics do not match the connector")
            return self._insert(node, term)
        if type(term) is Adder:
            atoms = frozenset(term._items)
            for atom in atoms:
                check_atom(atom, self.connector)
            if not context_equal(term, self.C(*atoms)):
                raise ValueError("Adder semantics do not match its syntax")
            return self._insert(ENode("C", atoms=atoms), term)
        if type(term) is not MediateTerm:
            raise ValueError("Expected an upstream category expression")
        p = term.processed_term
        if p is None or p.operation not in (CategoryOperations.ADD, CategoryOperations.ARROW,
                                             CategoryOperations.DISCARD):
            raise ValueError("Unsupported category operation")
        left, right = self.add(p.sink), self.add(p.source)
        node = ENode(p.operation.value, (left, right))
        if not context_equal(self.make_term(node), term):
            raise ValueError("Term semantics do not match its syntax")
        return self._insert(node, term)

    def make_term(self, node, choices=None):
        """Instantiate an e-node with supplied terms or class representatives."""
        if node.op == "C":
            return self.C(*node.atoms)
        if node.op == "I":
            return self.I
        if node.op == "O":
            return self.O
        ids = tuple(self.find(i) for i in node.children)
        if choices is None:
            a, b = (self.representative(i) for i in ids)
        else:
            a, b = (choices[i].expression for i in ids)
        if node.op == "+":
            return a + b
        if node.op == "*":
            return a * b
        if node.op == "-":
            return a - b
        raise ValueError("Unknown e-node operation")

    def union(self, a, b, rule="verified-equivalence", before=None, after=None):
        """Merge only classes with equal full graph semantics."""
        a, b = self.find(a), self.find(b)
        left, right = self.representative(a), self.representative(b)
        before = left if before is None else before
        after = right if after is None else after
        if (not context_equal(left, right) or not context_equal(before, left)
                or not context_equal(after, right) or not context_equal(before, after)):
            raise ValueError("Cannot merge contextually inequivalent graph equations")
        if a == b:
            return False
        # The older class provides a stable finite representative.
        lo, hi = sorted((a, b))
        self._parent[hi] = lo
        self.witnesses.append(RewriteWitness(rule, before, after))
        return True

    def rebuild(self):
        """Restore congruence after unions, merging duplicate canonical nodes."""
        while True:
            changed = False
            rebuilt = {}
            for node, owner in self._nodes.items():
                key = self._canonical(node)
                owner = self.find(owner)
                if key in rebuilt:
                    changed |= self.union(rebuilt[key], owner, "congruence")
                else:
                    rebuilt[key] = owner
            self._nodes = rebuilt
            if not changed:
                break
        self._nodes = {self._canonical(n): self.find(i) for n, i in self._nodes.items()}

    def snapshot(self):
        """Stable list of canonical e-nodes and class IDs."""
        self.rebuild()
        return tuple(self._nodes.items())

    def extract_all(self):
        """Minimum additive tree cost in the finite e-graph.

        A C leaf costs max(1, number of atoms); I/O cost 1. Each binary operator costs 1
        plus child costs. Positive costs ensure cycles cannot improve an
        optimum. A relaxation pass uses only previously finite child costs.
        """
        nodes = self.snapshot()
        best = {}
        while True:
            changed = False
            for node, owner in nodes:
                owner = self.find(owner)
                if node.op == "C":
                    cost = max(1, len(node.atoms))
                elif node.op in ("I", "O"):
                    cost = 1
                else:
                    children = tuple(self.find(i) for i in node.children)
                    if any(i not in best for i in children):
                        continue
                    cost = 1 + sum(best[i].cost for i in children)
                if owner in best and best[owner].cost <= cost:
                    continue
                expression = self.make_term(node, best)
                if not context_equal(expression, self.representative(owner)):
                    raise AssertionError("Extraction failed semantic verification")
                best[owner] = Extraction(expression, cost)
                changed = True
            if not changed:
                return best

    def extract(self, i):
        return self.extract_all()[self.find(i)]


def expression_cost(term):
    """The additive tree cost used by extraction (not printed length)."""
    if type(term) is Adder:
        return max(1, len(term._items))
    if type(term) in (Identity, Zero):
        return 1
    p = term.processed_term
    if p is None or p.operation not in (CategoryOperations.ADD, CategoryOperations.ARROW,
                                         CategoryOperations.DISCARD):
        raise ValueError("Unsupported expression in cost function")
    return 1 + expression_cost(p.sink) + expression_cost(p.source)
