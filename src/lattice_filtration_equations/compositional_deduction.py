"""Ordered, proof-checked deductions of binary graph neighborhoods.

The input consists of actual category terms and explicit integer premises.
Local completion never substitutes a partial graph by an equal graph:
it adds deduced frozen edges and restores the original interfaces.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from functools import reduce
from itertools import product
from math import lcm
from operator import add

from category_equations import Adder, Identity, Zero, from_operator
from .graph_completion import (Completion, _edges, _frame, _restore_boundary,
                               complete_relations, framed_gram)
from .semantics import context_equal
from .transformations import Lattice, LatticeMap


@dataclass(frozen=True)
class Premise:
    coefficients: tuple
    residual: tuple
    weights: tuple

    def follows_from(self, originals):
        """Check exact integer linear-combination provenance."""
        if (any(type(x) is not tuple for x in (self.weights,self.coefficients,self.residual))
                or type(originals) is not tuple or any(type(p) is not Premise for p in originals)
                or len(self.weights)!=len(originals) or not any(self.weights)
                or any(type(v) is not int for v in self.weights+self.coefficients+self.residual)
                or any(len(p.coefficients)!=len(self.coefficients)
                       or len(p.residual)!=len(self.residual) for p in originals)):
            return False
        return (all(sum(w*p.coefficients[i] for w,p in zip(self.weights,originals))==v
                    for i,v in enumerate(self.coefficients))
                and all(sum(w*p.residual[i] for w,p in zip(self.weights,originals))==v
                        for i,v in enumerate(self.residual)))


def _premises(rows,columns,relations,residuals):
    rel = tuple(tuple(c) for c in relations)
    res = (tuple((0,)*len(columns) for _ in rel) if residuals is None
           else tuple(tuple(x) for x in residuals))
    if (len(rel)!=len(res) or any(len(c)!=len(rows) or not any(c)
            or any(type(v) is not int for v in c) for c in rel)
            or any(len(x)!=len(columns) or any(type(v) is not int for v in x)
                   for x in res)):
        raise ValueError("Invalid integral relation or residual")
    return tuple(Premise(c,x,tuple(int(i==j) for j in range(len(rel))))
                 for i,(c,x) in enumerate(zip(rel,res)))


def eliminate_unknowns(originals,positions):
    """Row reduce only unknown coefficient columns; carry RHS and provenance.

    Scale each resulting rational row to integral coefficients. Known
    columns are not pivots. A zero coefficient row with nonzero residual
    is retained as a contradiction; no equation is silently discarded.
    """
    if not originals:
        return ()
    n,m = len(originals[0].coefficients),len(originals[0].residual)
    work = [list(map(native_fraction,p.coefficients+p.residual+p.weights)) for p in originals]
    pivot = 0
    for col in positions:
        found = next((i for i in range(pivot,len(work)) if work[i][col]),None)
        if found is None:
            continue
        work[pivot],work[found] = work[found],work[pivot]
        scale = work[pivot][col]
        work[pivot] = [x/scale for x in work[pivot]]
        for i,row in enumerate(work):
            if i!=pivot and row[col]:
                k = row[col]
                work[i] = [a-k*b for a,b in zip(row,work[pivot])]
        pivot += 1
        if pivot==len(work):
            break
    out = []
    for row in work:
        scale = lcm(*(x.denominator for x in row))
        v = tuple(int(scale*x) for x in row)
        p = Premise(v[:n],v[n:n+m],v[n+m:])
        if not p.follows_from(originals):
            raise AssertionError("Elimination provenance failed")
        if any(p.coefficients) or any(p.residual):
            out.append(p)
    return tuple(out)


def _holds(term,rows,columns,p):
    edges = _edges(term)
    return all(sum(c*int((u,v) in edges) for u,c in zip(rows,p.coefficients))==b
               for v,b in zip(columns,p.residual))


def _unknown_support(rows,known,p):
    return tuple(u for u,c in zip(rows,p.coefficients) if c and u not in known)


def _construct(term,rows,columns,known,p,comp):
    """Produce actual category stars from known neighborhoods and a premise.

    Recognize compact balanced, carry, copy and disjoint-union formulas.
    Otherwise synthesize a union of occupied Boolean signature cells,
    constructed by subtraction from the declared column universe.
    The integer completion is an independent verifier, not the source
    of the specialized formulas.
    """
    I,O,C = from_operator(term.operator)
    edges = _edges(term)
    inputs = tuple((u,c) for u,c in zip(rows,p.coefficients) if c and u in known)
    outputs = tuple((u,p.coefficients[rows.index(u)]) for u in comp.unknown)

    def root(target,u):
        return C(target)*C(*(v for v in columns if (u,v) in edges))

    if not any(p.residual):
        for sign in (1,-1):
            pos = tuple(u for u,c in inputs if sign*c==1)
            neg = tuple(u for u,c in inputs if sign*c==-1)
            outs = {sign*c:u for u,c in outputs}
            if len(inputs)==2 and len(pos)==2 and len(outputs)==2 and set(outs)=={-1,-2}:
                d,e = outs[-1],outs[-2]
                a,b = (root(d,u) for u in pos)
                x,y = (root(e,u) for u in pos)
                return "carry",((d,(a-b)+(b-a)),(e,x-(x-y)))
            if len(outputs)==1 and set(outs)=={-1}:
                d = outputs[0][0]
                if len(inputs)==3 and len(pos)==2 and len(neg)==1:
                    a,b = (root(d,u) for u in pos)
                    c = root(d,neg[0])
                    return "balanced",((d,((a+b)-c)+(a-(a-b))),)
                if len(inputs)==len(pos) and pos:
                    # Unique binary completion entails disjoint positives.
                    return ("copy" if len(pos)==1 else "disjoint-union",
                            ((d,reduce(add,(root(d,u) for u in pos))),))

    # General local decoding. Group columns by their *known* signature and
    # named residual. Solve each signature arithmetically without looking
    # at any output adjacency; build its cell from known category stars.
    buckets = {}
    for j,v in enumerate(columns):
        key = (tuple(int((u,v) in edges) for u,_ in inputs),p.residual[j])
        buckets.setdefault(key,[]).append(v)
    by_output = {u:[] for u,_ in outputs}
    for (bits,res),cols in buckets.items():
        rhs = res-sum(c*b for (_,c),b in zip(inputs,bits))
        choices = [x for x in product((0,1),repeat=len(outputs))
                   if sum(c*b for (_,c),b in zip(outputs,x))==rhs]
        if len(choices)!=1:
            raise AssertionError("Expected unique signature decoding")
        for (u,_),bit in zip(outputs,choices[0]):
            if not bit:
                continue
            # Start with the residual class, not the inferred columns.
            # Excluding every mismatched observed bit constructs exactly
            # this cell without putting a predicted destination in C.
            universe = C(u)*C(*columns)
            base = C(u)*C(*(v for v,b in zip(columns,p.residual) if b==res))
            excluded = []
            for (known_u,_),b in zip(inputs,bits):
                star = root(u,known_u)
                excluded.append(universe-star if b else star)
            cell = base-reduce(add,excluded) if excluded else base
            if _edges(cell)!=frozenset((u,v) for v in cols):
                raise AssertionError("Signature cell construction failed")
            by_output[u].append(cell)
    return "signature",tuple((u,reduce(add,parts) if parts else C(u)*C())
                             for u,parts in by_output.items())


def expression_cost(term):
    """Additive category tree cost, matching EGraph.extract_all.

    Count each C atom (empty C costs one), each literal and each binary
    operation. Shared subtrees count at each occurrence, not once.
    """
    if type(term) in (Identity,Zero):
        return 1
    if type(term) is Adder:
        return max(1,len(term._items))
    p = term.processed_term
    return 1+expression_cost(p.sink)+expression_cost(p.source)


def _adaptive_key(step, before):
    # Actual syntax, not Euclidean relation length. Include boundary
    # repair and append operations, excluding the existing expression.
    width = len(step.stars)
    cost = expression_cost(step.result)-expression_cost(before)
    return (F(cost,width),-width,
            sum(c!=0 for c in step.premise.coefficients),
            sum(c*c for c in step.premise.coefficients),
            step.premise.coefficients)


@dataclass(frozen=True)
class DeductionStep:
    known_before: tuple
    premise: Premise
    completion: object
    rule: str
    stars: tuple
    raw: object
    result: object

    @property
    def inferred(self):
        return self.completion.predicted

    def verify(self,before,rows,columns,known,originals,max_patterns):
        p = self.premise
        expected_known = tuple(u for u in rows if u in known)
        unknown = _unknown_support(rows,known,p)
        if (type(p) is not Premise or type(self.completion) is not Completion
                or type(self.known_before) is not tuple or type(self.stars) is not tuple
                or self.known_before!=expected_known or not unknown
                or not p.follows_from(originals)
                or not context_equal(before,self.completion.original)):
            return False
        check = complete_relations(before,rows,columns,unknown,(p.coefficients,),
                                   residuals=(p.residual,),max_patterns=max_patterns)
        if (not check.verify(max_patterns=max_patterns)
                or not self.completion.verify(max_patterns=max_patterns)
                or (check.rows,check.columns,check.unknown,check.relations,check.residuals)
                   !=(self.completion.rows,self.completion.columns,self.completion.unknown,
                      self.completion.relations,self.completion.residuals)
                or check.predicted!=self.completion.predicted
                or tuple(u for u,_ in self.stars)!=unknown):
            return False
        raw = before
        for (u,star),(v,ns) in zip(self.stars,check.predicted):
            if u!=v or _edges(star)!=frozenset((u,c) for c in ns):
                return False
            if star.operator is not before.operator:
                return False
            raw = raw+star
        return (context_equal(raw,self.raw)
                and context_equal(_restore_boundary(raw,before),self.result)
                and context_equal(check.result,self.result))


@dataclass(frozen=True)
class Deduction:
    original: object
    rows: tuple
    columns: tuple
    unknown: tuple
    premises: tuple
    steps: tuple
    status: str
    pattern_tests: int
    max_local_unknown: int
    result: object = None
    conflict: Premise | None = None
    formula_pairs: int = 0

    def verify_prefix(self):
        """Replay the ordered proof, including provenance and local uniqueness."""
        try:
            if (any(type(x) is not tuple for x in
                    (self.rows,self.columns,self.unknown,self.premises,self.steps))
                    or type(self.max_local_unknown) is not int
                    or not 1<=self.max_local_unknown<=12
                    or any(type(p) is not Premise or any(type(x) is not tuple for x in
                           (p.coefficients,p.residual,p.weights))
                           or any(type(v) is not int for v in p.coefficients+p.residual+p.weights)
                           for p in self.premises)
                    or any(type(s) is not DeductionStep for s in self.steps)):
                return False
            _frame(self.original,self.rows,self.columns,self.unknown)
            if self.premises!=_premises(self.rows,self.columns,
                                      tuple(p.coefficients for p in self.premises),
                                      tuple(p.residual for p in self.premises)):
                return False
            known = set(self.rows)-set(self.unknown)
            before = self.original
            for step in self.steps:
                if not step.verify(before,self.rows,self.columns,known,self.premises,
                                   2**self.max_local_unknown):
                    return False
                known.update(u for u,_ in step.inferred)
                before = step.result
            return True
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False

    def verify(self):
        """Check a complete deduction, not an inconclusive/failed prefix."""
        if self.status!="unique" or self.result is None or not self.verify_prefix():
            return False
        inferred = tuple(u for step in self.steps for u,_ in step.inferred)
        final = self.steps[-1].result if self.steps else self.original
        return (len(inferred)==len(self.unknown) and set(inferred)==set(self.unknown)
                and context_equal(final,self.result)
                and all(_holds(final,self.rows,self.columns,p) for p in self.premises))

    def verify_conflict(self):
        """A contradiction in a forced prefix rules out any global solution."""
        if self.status!="infeasible" or type(self.conflict) is not Premise or not self.verify_prefix():
            return False
        p = self.conflict
        if not p.follows_from(self.premises):
            return False
        known = set(self.rows)-set(self.unknown)
        known.update(u for step in self.steps for u,_ in step.inferred)
        before = self.steps[-1].result if self.steps else self.original
        unknown = _unknown_support(self.rows,known,p)
        if not unknown:
            return not _holds(before,self.rows,self.columns,p)
        if len(unknown)>self.max_local_unknown:
            return False
        return complete_relations(before,self.rows,self.columns,unknown,(p.coefficients,),
                                  residuals=(p.residual,),
                                  max_patterns=2**self.max_local_unknown).status=="infeasible"


def deduce(term,rows,columns,unknown,relations,*,residuals=None,
           max_local_unknown=2,eliminate=True,adaptive=False,compact=False):
    """Schedule local unique deductions, optionally reducing a stalled system.

    Local pattern count includes failed/ambiguous attempts; it excludes
    formula synthesis, elimination and verification. The local width
    bounds binary pattern enumeration, not time or expression size.
    Adaptive mode examines all eligible premises at each prefix, retaining
    the least incremental tree cost per inferred row among unique local
    completions. A certified contradiction takes priority. A stalled result
    is inconclusive, never proof of ambiguity. Opt-in compact synthesis
    searches a bounded grammar of known stars and residual classes, then
    retains it only if the repaired actual tree is cheaper. Formula-pair
    probes are counted separately from binary pattern tests.
    """
    rows,columns,unknown,_ = _frame(term,rows,columns,unknown)
    if type(max_local_unknown) is not int or not 1<=max_local_unknown<=12:
        raise ValueError("Expected local unknown width between 1 and 12")
    if any(type(x) is not bool for x in (eliminate,adaptive,compact)):
        raise ValueError("Expected Boolean scheduling and synthesis options")
    originals = _premises(rows,columns,relations,residuals)
    known = set(rows)-set(unknown)
    before,steps,tests,formula_pairs = term,[],0,0

    def done(status,result=None,conflict=None):
        d = Deduction(term,rows,columns,unknown,originals,tuple(steps),status,
                      tests,max_local_unknown,result,conflict,formula_pairs)
        if status=="unique" and not d.verify():
            raise AssertionError("Complete deduction failed replay")
        if status=="infeasible" and not d.verify_conflict():
            raise AssertionError("Conflict failed replay")
        return d

    def scan(premises):
        nonlocal before,tests,formula_pairs
        # First reject contradictions among already resolved rows.
        for p in premises:
            if not _unknown_support(rows,known,p) and not _holds(before,rows,columns,p):
                return "conflict",p
        best = None
        for p in premises:
            active = _unknown_support(rows,known,p)
            if not active or len(active)>max_local_unknown:
                continue
            comp = complete_relations(before,rows,columns,active,(p.coefficients,),
                                      residuals=(p.residual,),
                                      max_patterns=2**max_local_unknown)
            tests += comp.pattern_tests
            if comp.status=="infeasible":
                return "conflict",p
            if comp.status!="unique":
                continue
            rule,stars = _construct(before,rows,columns,known,p,comp)
            # Formula recognition can order outputs by coefficient rather
            # than frame order. Normalize for independent witness replay.
            by_label = dict(stars)
            stars = tuple((u,by_label[u]) for u in active)
            raw = reduce(add,(star for _,star in stars),before)
            result = _restore_boundary(raw,before)
            if compact:
                # The candidate is synthesized from known stars and the
                # premise, not from comp.predicted. Replay below is independent.
                from .formula_synthesis import compact_stars
                candidate,pairs = compact_stars(before,rows,columns,known,p,active)
                formula_pairs += pairs
                if candidate is not None:
                    new_rule,new_stars = candidate
                    new_raw = reduce(add,(star for _,star in new_stars),before)
                    new_result = _restore_boundary(new_raw,before)
                    if expression_cost(new_result)<expression_cost(result):
                        rule,stars,raw,result = new_rule,new_stars,new_raw,new_result
            step = DeductionStep(tuple(u for u in rows if u in known),p,comp,
                                 rule,stars,raw,result)
            if not step.verify(before,rows,columns,known,originals,2**max_local_unknown):
                raise AssertionError("Local category derivation failed")
            if not adaptive:
                best = step
                break
            if best is None or _adaptive_key(step,before)<_adaptive_key(best,before):
                best = step
        if best is None:
            return "stalled",None
        steps.append(best)
        known.update(u for u,_ in best.stars)
        before = best.result
        return "progress",None

    while True:
        action,p = scan(originals)
        if action=="conflict":
            return done("infeasible",conflict=p)
        # Re-enter the consistency scan even after the final row is
        # inferred: other premises may contradict the forced prefix.
        if action=="progress":
            continue
        if len(known)==len(rows):
            return done("unique",before)
        if eliminate:
            derived = eliminate_unknowns(originals,tuple(i for i,u in enumerate(rows)
                                                        if u not in known))
            action,p = scan(derived)
            if action=="conflict":
                return done("infeasible",conflict=p)
            if action=="progress":
                continue
        return done("stalled")


def relation_block(deduction,regularizer=1):
    """Check the joint typed pullback of independent original relations.

    The predicted block is r*T*T^T + E*E^T, where rows of T are
    relations and rows of E their named residuals. The actual block
    comes from the independently reconstructed frame Gram. A dependent
    relation family is not a positive-rank embedding and is rejected.
    """
    if not deduction.verify():
        raise ValueError("Expected a complete verified deduction")
    p = deduction.premises
    if not p:
        raise ValueError("Expected at least one relation")
    g = framed_gram(deduction.result,deduction.rows,deduction.columns,regularizer)
    h = tuple(tuple(regularizer*sum(a*b for a,b in zip(x.coefficients,y.coefficients))
                    +sum(a*b for a,b in zip(x.residual,y.residual))
                    for y in p) for x in p)
    matrix = tuple(tuple(x.coefficients[i] for x in p) for i in range(len(deduction.rows)))
    mapping = LatticeMap(Lattice("relations",h),Lattice("frame",g),matrix)
    if not mapping.is_isometric_embedding:
        raise AssertionError("Joint relation pullback failed")
    return mapping
