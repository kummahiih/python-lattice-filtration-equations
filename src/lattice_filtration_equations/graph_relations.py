"""Collective adjacency relations as checked category-equation derivations.

A balanced four-row relation is exact, not a canonical-filtration claim.
The direct column-signature control needs no geometry.
"""
from dataclasses import dataclass
from functools import reduce
from itertools import combinations
from operator import add

from category_equations import from_operator, EquationMap, simplify
from .embedding import embed_equation, _order
from .semantics import context_equal, check_atom
from .egraph import expression_cost
from .candidates import intersection_candidates, lattice_candidates
from .saturation import saturate
from .transformations import (Lattice, LatticeMap, change_basis,
                              prefix_quotient, prefix_inclusion,
                              TransformationDiagram)


@dataclass(frozen=True)
class Relation:
    coefficients: tuple
    diagonal: int
    cross: int
    norm: int
    residual: tuple
    regularizer: int

    @property
    def exact(self):
        return self.norm == self.regularizer * sum(x*x for x in self.coefficients)


def certificate(embedding, coefficients):
    c = tuple(coefficients)
    if (len(c) != len(embedding.rows) or
            any(type(x) is not int for x in c) or not any(c)):
        raise ValueError("Expected nonzero integral row coefficients")
    g = embedding.gram
    diagonal = sum(x*x*g[i][i] for i, x in enumerate(c))
    cross = 2*sum(c[i]*c[j]*g[i][j] for i,j in combinations(range(len(c)),2))
    residual = tuple(sum(x*row[j] for x,row in zip(c,embedding.adjacency))
                     for j in range(len(embedding.columns)))
    norm = diagonal + cross
    if norm != sum(x*x for x in residual) + embedding.regularizer*sum(x*x for x in c):
        raise AssertionError("Gram and incidence certificates disagree")
    return Relation(c,diagonal,cross,norm,residual,embedding.regularizer)


def _groups(e, indices):
    """Partition columns by nonempty incidence signature on selected rows."""
    groups = {}
    for col in e.columns:
        signature = tuple(i for i in indices if col in e.neighborhoods[i])
        if signature:
            groups.setdefault(signature, []).append(col)
    return tuple((tuple(e.rows[i] for i in sig), tuple(cols))
                 for sig,cols in sorted(groups.items()))


@dataclass(frozen=True)
class Derivation:
    original: object
    groups: tuple
    residual: object
    raw: object
    trimmed: object
    result: object
    relation: Relation | None

    def verify(self):
        """Check the supplied incidence witness and each graph interface."""
        try:
            term, rel = self.original, self.relation
            e = embed_equation(term, 1 if rel is None else rel.regularizer)
            if not e.rows:
                return False
            if rel is None:
                indices = tuple(range(len(e.rows)))
            else:
                if type(rel) is not Relation or not _balanced(e, rel):
                    return False
                indices = tuple(i for i, x in enumerate(rel.coefficients) if x)
            if self.groups != _groups(e, indices):
                return False

            # Read expected stars and ports directly from the input.
            # Trimming can remove exposed ports but cannot add any.
            rows, cols = set(e.rows), set(e.columns)
            remaining = rows.difference(e.rows[i] for i in indices)
            edges = {(edge.source, edge.sink) for edge in term.operations}
            rest = {(u, v) for u, v in edges if u in remaining}
            if rest:
                if not _matches(self.residual, term.operator, rest,
                                remaining, {v for _, v in rest}):
                    return False
            elif self.residual is not None:
                return False
            return (_matches(self.raw, term.operator, edges, rows, cols)
                    and _matches(self.trimmed, term.operator, edges,
                                 rows & term.sinks, cols & term.sources)
                    and context_equal(self.result, term)
                    and _matches(term, term.operator, edges, term.sinks, term.sources))
        except (AttributeError, TypeError, ValueError, ArithmeticError):
            return False


def _matches(term, operator, edges, sinks, sources):
    if (term.operator is not operator or term.operations.operator is not operator
            or term.sinks != sinks or term.sources != sources
            or term.is_identity() or term.is_zero()):
        return False
    for atom in sinks | sources:
        check_atom(atom, operator)
    return (all(edge.operator is operator for edge in term.operations)
            and {(edge.source, edge.sink) for edge in term.operations} == edges)


def _balanced(e, rel):
    """Check cancellation column by column without reconstructing the Gram."""
    c = rel.coefficients
    if (type(c) is not tuple or len(c) != len(e.rows)
            or any(type(x) is not int for x in c)
            or sorted(x for x in c if x) != [-1, -1, 1, 1]
            or type(rel.residual) is not tuple
            or any(type(x) is not int for x in
                   (rel.diagonal, rel.cross, rel.norm, *rel.residual))):
        return False
    totals = dict.fromkeys(e.columns, 0)
    diagonal = 0
    for sign, neighbors in zip(c, e.neighborhoods):
        if sign:
            diagonal += len(neighbors) + e.regularizer
            for col in neighbors:
                totals[col] += sign
    # Zero incidence residual leaves exactly four regularizer terms.
    norm = 4 * e.regularizer
    return (not any(totals.values()) and rel.residual == tuple(totals.values())
            and (rel.diagonal, rel.cross, rel.norm) == (diagonal, norm - diagonal, norm))


def _derive(term,e,indices,relation=None):
    I,O,C = from_operator(term.operator)
    for endpoint in term.sinks | term.sources:
        check_atom(endpoint,term.operator)
    for edge in term.operations:
        check_atom(edge.source,term.operator)
        check_atom(edge.sink,term.operator)
    groups = _groups(e,indices)
    pieces = [C(*rows)*C(*cols) for rows,cols in groups]
    rest = [C(row)*C(*_order(ns)) for i,(row,ns) in
            enumerate(zip(e.rows,e.neighborhoods)) if i not in indices]
    residual = reduce(add,rest) if rest else None
    raw = reduce(add,pieces + rest)

    def boundary(s,t):
        parts = ([C(*_order(s))*O] if s else []) + ([O*C(*_order(t))] if t else [])
        return reduce(add,parts) if parts else None

    extra = boundary(raw.sinks-term.sinks,raw.sources-term.sources)
    trimmed = raw-extra if extra is not None else raw
    missing = boundary(term.sinks-trimmed.sinks,term.sources-trimmed.sources)
    result = trimmed+missing if missing is not None else trimmed
    d = Derivation(term,groups,residual,raw,trimmed,result,relation)
    if not d.verify():
        raise AssertionError("Collective proposal failed contextual verification")
    return d


def direct_grouping(term, regularizer=1):
    """Geometry-free whole-column partition, a stronger direct control."""
    e = embed_equation(term,regularizer)
    return _derive(term,e,tuple(range(len(e.rows)))) if e.rows else None


def collective_candidates(term, regularizer=1, *, max_relations=100):
    """Bounded balanced four-row sign search; no shortest-vector claim.

    The first selected row is positive (sign reversal duplicates a relation).
    Count every examined sign pattern, including failures. Only exact
    cancellation is accepted: a small residual is not a graph identity.
    """
    if type(max_relations) is not int or max_relations < 0:
        raise ValueError("Expected a nonnegative relation budget")
    e = embed_equation(term,regularizer)
    examined,found = 0,[]
    for indices in combinations(range(len(e.rows)),4):
        for other in indices[1:]:
            if examined >= max_relations:
                return examined,tuple(found)
            positive = (indices[0],other)
            c = tuple(1 if i in positive else -1 if i in indices else 0
                      for i in range(len(e.rows)))
            examined += 1
            rel = certificate(e,c)
            if rel.exact:
                d = _derive(term,e,indices,rel)
                # With two positive and two negative rows, every occupied
                # signature is a cross pair or the entire four-row support.
                if any(sum(c[e.rows.index(row)] for row in rows) != 0
                       for rows,_ in d.groups):
                    raise AssertionError("Unbalanced signature")
                found.append(d)
    return examined,tuple(found)


def example(m=3, *, perturb=False, boundary=False):
    if type(m) is not int or m < 1:
        raise ValueError("Expected positive motif multiplicity")
    I,O,C = from_operator(lambda a,b: None)
    x,y,z,w = (tuple(f"{k}{i}" for i in range(m)) for k in "xyzw")
    term = (C("a")*C(*(x+y)) + C("b")*C(*(z+w)) +
            C("c")*C(*(x+z)) + C("d")*C(*(y+w)))
    if perturb:
        term = term + C("a")*C("extra")
    if boundary:
        term = term*O + O*C("loose") + C(I)
    return term


def quotient_bridge(term, derivation):
    """Build an adapted quotient from a graph-discovered primitive line.

    The direct quotient matrix is derived from coefficient elimination,
    independently of the adapted-basis inverse. No graph operation is a
    matrix operation. No assertion about canonical filtration is made.
    """
    if not context_equal(term,derivation.original) or not derivation.verify():
        raise ValueError("Expected verified derivation of this graph")
    if derivation.relation is None:
        raise ValueError("Expected a geometric relation, not only grouping")
    e = embed_equation(term, derivation.relation.regularizer)
    rel = certificate(e,derivation.relation.coefficients)
    if rel != derivation.relation or not rel.exact:
        raise ValueError("Expected exact graph relation")
    c = rel.coefficients
    p = c.index(1)
    n = len(c)
    rest = tuple(j for j in range(n) if j != p)
    # Graph path alternatives are expressed before metric computation.
    I,O,C = from_operator(lambda a,b: None)
    expanded = C("L")*C("A")*C("Q") + C("L")*C("Q")
    compact = C("L")*(C("A")+I)*C("Q")
    if not context_equal(expanded,compact):
        raise AssertionError("Graph path factoring failed")
    L = Lattice("L",e.gram)
    b = change_basis(L,tuple((c[i],)+tuple(int(i==j) for j in rest)
                              for i in range(n)),"A")
    inc = prefix_inclusion(b.source,1,"W").then(b)
    q = prefix_quotient(b.source,1,"Q")
    direct = LatticeMap(L,q.map.target,tuple(tuple(int(i==j)-c[j]*int(i==p)
                          for i in range(n)) for j in rest))
    d = TransformationDiagram((b.inverse(),q.map,direct))
    D = d.C
    before = D("L")*D("A")*D("Q")+D("L")*D("Q")
    after = D("L")*(D("A")+d.I)*D("Q")
    identity = d.prove_paths(("L","A","Q"),("L","Q"))
    if not (b.is_isometric_isomorphism and inc.is_isometric_embedding and q.verify()
            and inc.pullback()==((rel.norm,),)
            and identity.verify() and d.verify_rewrite(before,after)
            and all(x==0 for row in inc.then(direct).matrix for x in row)):
        raise AssertionError("Typed quotient bridge failed")
    return inc,q,direct,identity


def main():
    term = example()
    examined,ds = collective_candidates(term)
    d, = ds
    print("Original:",term)
    print("Relation:",d.relation)
    print("Groups:",d.groups)
    print("Rewrite:",d.result)
    print("Candidate counts: pair intersection",len(intersection_candidates(term)),
          "pair geometry",len(lattice_candidates(term)),
          "collective",len(ds),"examined",examined)
    print("Tree costs:",expression_cost(term),expression_cost(d.result),
          "direct grouping",expression_cost(direct_grouping(term).result))
    for structural in (False,True):
        I,O,C = from_operator(term.operator)
        result,path = simplify(term,20,EquationMap(I,O,C,structural=structural))
        print("Upstream",structural,expression_cost(result),"path",len(path),
              "context",context_equal(result,term))
    for mode in ("plain","intersection","lattice","grouping","collective"):
        r = saturate(term,mode=mode,max_rounds=2,max_nodes=500)
        print(mode,r.cost,"proposals",r.proposals,"geometric",r.geometric_proposals,
              "rejected",r.rejected_proposals,
              "nodes",r.created_enodes,r.stop_reason)
    print("Near relation:",collective_candidates(example(perturb=True))[0:1],
          "accepted",len(collective_candidates(example(perturb=True))[1]))
    print("Typed quotient:",quotient_bridge(term,d)[-1].verify())


if __name__ == "__main__":
    main()
