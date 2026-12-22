"""Deduce missing binary neighborhoods from exact incidence constraints.

Unlike saturation, completion changes frozen edges. It preserves the
specified partial term's exposed interfaces, not its graph equality.
The finite labeled frame is explicit, including empty rows/columns.
"""
from dataclasses import dataclass
from itertools import product
from math import lcm, prod

from category_equations import Category, Identity, Zero, from_operator
from sympy import Matrix, eye

from .embedding import _order
from .semantics import check_atom, context_equal
from .transformations import Lattice, LatticeMap


_REPLAY_LIMIT = 4096


class PatternBudgetExceeded(ValueError):
    """The allowed number of binary patterns per column is too small."""


def _check_limit(max_patterns):
    if type(max_patterns) is not int or max_patterns<1:
        raise ValueError("Expected a positive pattern budget")


def _edges(term):
    return frozenset((edge.source,edge.sink) for edge in term.operations)


def _frame(term,rows,columns,unknown):
    rows,columns,unknown = tuple(rows),tuple(columns),tuple(unknown)
    if (not rows or not unknown or len(set(rows)) != len(rows)
            or len(set(columns)) != len(columns)
            or len(set(unknown)) != len(unknown) or not set(unknown)<=set(rows)):
        raise ValueError("Expected distinct frame labels and a nonempty unknown subset")
    if not isinstance(term,Category) or type(term) in (Identity,Zero):
        raise ValueError("Completion requires an ordinary partial term")
    if (term.operations.operator is not term.operator
            or any(edge.operator is not term.operator for edge in term.operations)):
        raise ValueError("Expected all operations on the completion connector")
    if any(isinstance(v,Category) for v in rows+columns):
        raise ValueError("Frame labels must be ordinary vertices")
    for v in term.sinks | term.sources:
        check_atom(v,term.operator)
    edges = _edges(term)
    for a,b in edges:
        check_atom(a,term.operator)
        check_atom(b,term.operator)
        if a in unknown:
            raise ValueError("Unknown rows must have no known frozen outgoing edges")
        if a in rows and b not in columns:
            raise ValueError("Known frame edge outside declared column universe")
    return rows,columns,unknown,edges


def framed_gram(term,rows,columns,regularizer=1):
    """Exact Gram on an explicit frame, retaining even zero rows/columns.

    Unlike embed_equation, this frame is caller-specified. Edges from
    rows outside it are not included; edges out of it are rejected.
    This numerical incidence reader does not certify connector coherence;
    completion and replay validate that separately before extracting edges.
    """
    rows,columns = tuple(rows),tuple(columns)
    if (type(regularizer) is not int or regularizer<=0
            or not rows or len(set(rows))!=len(rows)
            or len(set(columns))!=len(columns)):
        raise ValueError("Invalid frame or regularizer")
    edges = _edges(term)
    if any(a in rows and b not in columns for a,b in edges):
        raise ValueError("Frame edge outside column universe")
    ns = tuple(frozenset(v for v in columns if (u,v) in edges) for u in rows)
    return tuple(tuple(len(a&b)+regularizer*int(i==j)
                       for j,b in enumerate(ns)) for i,a in enumerate(ns))


def _restore_boundary(raw,original):
    I,O,C = from_operator(original.operator)
    result = raw
    s,t = result.sinks-original.sinks,result.sources-original.sources
    if s:
        result = result-C(*_order(s))*O
    if t:
        result = result-O*C(*_order(t))
    s,t = original.sinks-result.sinks,original.sources-result.sources
    if s:
        result = result+C(*_order(s))*O
    if t:
        result = result+O*C(*_order(t))
    return result


@dataclass(frozen=True)
class Completion:
    original: object
    rows: tuple
    columns: tuple
    unknown: tuple
    relations: tuple
    residuals: tuple
    column_counts: tuple
    pattern_tests: int
    count: int
    status: str
    predicted: tuple = ()
    raw: object = None
    result: object = None

    def verify(self,*,max_patterns=_REPLAY_LIMIT):
        """Replay the finite column count and the unique graph, if any.

        Return False for invalid, infeasible or ambiguous records and
        when the caller's budget is insufficient to establish uniqueness.
        """
        try:
            return self._replay(max_patterns=max_patterns)
        except ValueError:
            return False

    def _replay(self,*,max_patterns):
        """Keep budget errors distinct for callers that require a certificate."""
        _check_limit(max_patterns)
        try:
            if (self.status!="unique" or type(self.count) is not int or self.count!=1
                    or self.result is None or self.raw is None
                    or any(type(x) is not tuple for x in
                           (self.rows,self.columns,self.unknown,self.relations,
                            self.residuals,self.column_counts,self.predicted))
                    or any(type(row) is not tuple or any(type(x) is not int for x in row)
                           for row in self.relations+self.residuals)
                    or any(type(x) is not int for x in self.column_counts)
                    or type(self.pattern_tests) is not int
                    or any(type(p) is not tuple or len(p)!=2 or type(p[1]) is not tuple
                           for p in self.predicted)):
                return False
            replay = _complete_relations(self.original,self.rows,self.columns,self.unknown,
                                         self.relations,residuals=self.residuals,
                                         max_patterns=max_patterns)
            return (replay.status=="unique" and self.column_counts==replay.column_counts
                    and self.pattern_tests==replay.pattern_tests
                    and self.predicted==replay.predicted
                    and context_equal(self.raw,replay.raw)
                    and context_equal(self.result,replay.result))
        except PatternBudgetExceeded:
            raise
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False


def complete_relations(term,rows,columns,unknown,relations,*,residuals=None,
                       max_patterns=256):
    """Solve exact finite binary constraints; see _complete_relations."""
    out = _complete_relations(term,rows,columns,unknown,relations,
                              residuals=residuals,max_patterns=max_patterns)
    if out.status=="unique" and not out.verify(max_patterns=max_patterns):
        raise AssertionError("Completion witness failed")
    return out


def _complete_relations(term,rows,columns,unknown,relations,*,residuals=None,
                        max_patterns=256):
    """Solve exact integer row constraints on a finite binary frame.

    Each equation has one named coefficient per row and one integer
    residual per column (zero by default). Unknown rows are entirely
    unknown, not partially observed. The per-column search enumerates
    2**len(unknown) patterns; max_patterns bounds this number, not time.
    No graph is guessed when there are zero or multiple completions.
    """
    rows,columns,unknown,edges = _frame(term,rows,columns,unknown)
    relations = tuple(tuple(c) for c in relations)
    if any(len(c)!=len(rows) or not any(c) or any(type(x) is not int for x in c)
           for c in relations):
        raise ValueError("Expected nonzero integral coefficient rows")
    residuals = (tuple((0,)*len(columns) for _ in relations) if residuals is None
                 else tuple(tuple(r) for r in residuals))
    if (len(residuals)!=len(relations) or
            any(len(r)!=len(columns) or any(type(x) is not int for x in r)
                for r in residuals)):
        raise ValueError("Expected an integral residual for each relation and column")
    _check_limit(max_patterns)
    if len(unknown)>=max_patterns.bit_length():
        raise PatternBudgetExceeded("Per-column pattern budget exceeded")
    positions = tuple(rows.index(u) for u in unknown)
    known = tuple(i for i,u in enumerate(rows) if u not in unknown)
    weights = tuple(tuple(c[i] for i in positions) for c in relations)
    patterns = tuple(product((0,1),repeat=len(unknown)))
    # Precompute the left side for each binary pattern.
    signatures = tuple(tuple(sum(w*x for w,x in zip(c,bits)) for c in weights)
                       for bits in patterns)
    matches = []
    for j,v in enumerate(columns):
        rhs = tuple(res[j]-sum(c[i]*int((rows[i],v) in edges) for i in known)
                    for c,res in zip(relations,residuals))
        matches.append(tuple(bits for bits,s in zip(patterns,signatures) if s==rhs))
    counts = tuple(map(len,matches))
    count = prod(counts)
    status = "infeasible" if count==0 else "unique" if count==1 else "ambiguous"
    args = (term,rows,columns,unknown,relations,residuals,counts,
            len(patterns)*len(columns),count,status)
    if status!="unique":
        return Completion(*args)
    predicted = tuple((u,tuple(v for v,m in zip(columns,matches) if m[0][i]))
                      for i,u in enumerate(unknown))
    I,O,C = from_operator(term.operator)
    raw = term
    for u,ns in predicted:
        if ns:
            raw = raw+C(u)*C(*ns)
    result = _restore_boundary(raw,term)
    return Completion(*args,predicted,raw,result)


def _verify_deduction(completion, relations, unknown_positions, recorded, rebuild):
    """Replay every intermediate from the original, not the claimed fields."""
    try:
        if (type(completion) is not Completion or not completion.verify()
                or len(completion.rows)!=4 or completion.relations!=relations
                or completion.unknown!=tuple(completion.rows[i] for i in unknown_positions)
                or completion.residuals!=((0,)*len(completion.columns),)):
            return False
        expected = rebuild(completion.original,completion.rows,completion.columns)
        return (len(recorded)==len(expected)
                and all(isinstance(a,Category) and context_equal(a,b)
                    for a,b in zip(recorded,expected))
                and context_equal(recorded[-1],completion.result))
    except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
        return False


def _balanced_terms(term,rows,columns):
    I,O,C = from_operator(term.operator)
    edges = _edges(term)
    a,b,c = (C(rows[3])*C(*(v for v in columns if (u,v) in edges))
             for u in rows[:3])
    union = a+b
    intersection = a-(a-b)
    difference = union-c
    inferred = difference+intersection
    raw = term+inferred
    return union,intersection,difference,inferred,raw,_restore_boundary(raw,term)


@dataclass(frozen=True)
class BalancedDeduction:
    completion: Completion
    positive_union: object = None
    intersection: object = None
    difference: object = None
    inferred_star: object = None
    raw: object = None
    result: object = None

    def verify(self):
        return _verify_deduction(self.completion, ((1,1,-1,-1),), (3,),
                                 (self.positive_union,self.intersection,self.difference,
                                  self.inferred_star,self.raw,self.result), _balanced_terms)


def balanced_deduction(term,rows,columns):
    """Construct D = ((A union B) minus C) union (A intersect B).

    The three observed neighborhoods are re-rooted at the missing row.
    Graph subtraction also removes ports; explicit boundary repair is
    required. Compare against the independent integer-column solver.
    """
    rows,columns = tuple(rows),tuple(columns)
    if len(rows)!=4:
        raise ValueError("Expected four rows in A,B,C,D order")
    completion = complete_relations(term,rows,columns,(rows[3],),((1,1,-1,-1),))
    if completion.status!="unique":
        return BalancedDeduction(completion)
    out = BalancedDeduction(completion,*_balanced_terms(term,rows,columns))
    if not out.verify():
        raise AssertionError("Category-algebra deduction differs from integer solution")
    return out


@dataclass(frozen=True)
class GramDeduction:
    status: str
    relations: tuple
    completion: Completion | None
    actual_gram: tuple | None = None
    ranks: tuple = ()  # known Gram, full Gram, unknown-column kernel matrix

    @property
    def known_spans(self):
        return bool(self.ranks) and self.ranks[0]==self.ranks[1]

    @property
    def result(self):
        # A kernel witness alone is not a full Gram certificate.
        return self.completion.result if self.status=="verified" else None


def complete_from_gram(term,rows,columns,unknown,gram,regularizer=1,*,max_patterns=256):
    """Extract exact kernel constraints from an independently specified Gram.

    The known principal block must match the partial graph. A unique
    kernel completion is then checked against the *entire* target Gram.
    If the kernel is insufficient, report underdetermined_by_kernel,
    not that multiple full-Gram completions exist.
    """
    rows,columns,unknown,_ = _frame(term,rows,columns,unknown)
    target = tuple(tuple(row) for row in gram)
    n = len(rows)
    if (type(regularizer) is not int or regularizer<=0 or len(target)!=n
            or any(len(row)!=n or any(type(x) is not int for x in row) for row in target)
            or any(target[i][j]!=target[j][i] for i in range(n) for j in range(n))):
        raise ValueError("Expected a symmetric integer regularized Gram")
    h = Matrix(target)-regularizer*eye(n)
    if h.is_positive_semidefinite is not True:
        raise ValueError("Unregularized Gram must be positive semidefinite")
    known = tuple(i for i,u in enumerate(rows) if u not in unknown)
    partial = framed_gram(term,rows,columns,regularizer)
    if any(partial[i][j]!=target[i][j] for i in known for j in known):
        return GramDeduction("inconsistent_known_block",(),None)
    relations = []
    for v in h.nullspace():
        factor = lcm(*(int(x.q) for x in v))
        c = tuple(int(factor*x) for x in v)
        if next(x for x in c if x)<0:
            c = tuple(-x for x in c)
        relations.append(c)
    relations = tuple(relations)
    # Dimension of the projection of ker(H) to unknown coordinates.
    # Its kernel consists precisely of relations on known rows.
    known_rank = h.extract(known,known).rank()
    full_rank = n-len(relations)
    unknown_positions = tuple(rows.index(u) for u in unknown)
    unknown_rank = (Matrix([[c[i] for i in unknown_positions] for c in relations]).rank()
                    if relations else 0)
    ranks = tuple(map(int,(known_rank,full_rank,unknown_rank)))
    if unknown_rank != len(unknown)-(full_rank-known_rank):
        raise AssertionError("Kernel projection rank identity failed")
    comp = complete_relations(term,rows,columns,unknown,relations,max_patterns=max_patterns)
    if comp.status=="infeasible":
        return GramDeduction("infeasible",relations,comp,ranks=ranks)
    if comp.status=="ambiguous":
        return GramDeduction("underdetermined_by_kernel",relations,comp,ranks=ranks)
    actual = framed_gram(comp.result,rows,columns,regularizer)
    return GramDeduction("verified" if actual==target else "inconsistent_gram",
                         relations,comp,actual,ranks)


def relation_pullback(completion,index=0,regularizer=1,*,max_patterns=_REPLAY_LIMIT):
    """Independent typed metric certificate for a completed relation line.

    Pass the per-column replay budget explicitly for wider completions.
    PatternBudgetExceeded means replay could not establish validity.
    """
    if type(completion) is not Completion or not completion._replay(max_patterns=max_patterns):
        raise ValueError("Expected a verified unique completion")
    if type(index) is not int or not 0<=index<len(completion.relations):
        raise ValueError("Expected an in-range relation index")
    c,res = completion.relations[index],completion.residuals[index]
    g = framed_gram(completion.result,completion.rows,completion.columns,regularizer)
    norm = sum(x*x for x in res)+regularizer*sum(x*x for x in c)
    mapping = LatticeMap(Lattice("relation",((norm,),)),Lattice("frame",g),
                         tuple((x,) for x in c))
    if not mapping.is_isometric_embedding:
        raise AssertionError("Relation metric certificate failed")
    return mapping


def example(m=3):
    """Only three observed rows; the target Gram is specified by counts."""
    if type(m) is not int or m<1:
        raise ValueError("Expected positive multiplicity")
    I,O,C = from_operator(lambda a,b: None)
    x,y,z,w = (tuple(f"{k}{i}" for i in range(m)) for k in "xyzw")
    term = (C("a")*C(*(x+y))+C("b")*C(*(z+w))+C("c")*C(*(x+z)))*O
    term = term+O*C("loose")+C(I)
    rows,columns = ("a","b","c","d"),x+y+z+w
    gram = ((2*m+1,0,m,m),(0,2*m+1,m,m),(m,m,2*m+1,0),(m,m,0,2*m+1))
    return term,rows,columns,gram



def _carry_terms(term,rows,columns):
    I,O,C = from_operator(term.operator)
    edges = _edges(term)

    def rooted(u):
        return tuple(C(u)*C(*(v for v in columns if (a,v) in edges))
                     for a in rows[:2])

    a,b = rooted(rows[2])
    exclusive = (a-b)+(b-a)
    a,b = rooted(rows[3])
    common = a-(a-b)
    raw = term+exclusive+common
    return exclusive,common,raw,_restore_boundary(raw,term)


@dataclass(frozen=True)
class CarryDeduction:
    completion: Completion
    exclusive_star: object
    common_star: object
    raw: object
    result: object

    def verify(self):
        return _verify_deduction(self.completion, ((1,1,-1,-2),), (2,3),
                                 (self.exclusive_star,self.common_star,self.raw,self.result),
                                 _carry_terms)


def carry_deduction(term,rows,columns):
    """For a+b=d+2e, d is exclusive incidence and e shared incidence.

    Binary arithmetic determines both rows even with one linear relation
    and two unknown coefficients. Derive actual stars using + and -.
    """
    rows,columns = tuple(rows),tuple(columns)
    if len(rows)!=4:
        raise ValueError("Expected A,B,D,E row order")
    comp = complete_relations(term,rows,columns,rows[2:],((1,1,-1,-2),))
    if comp.status!="unique":
        raise AssertionError("Every pair of known bits has a unique carry")
    out = CarryDeduction(comp,*_carry_terms(term,rows,columns))
    if not out.verify():
        raise AssertionError("Carry expression disagrees with integer solution")
    return out


def carry_example():
    I,O,C = from_operator(lambda a,b: None)
    term = C("a")*C("x","z")+C("b")*C("y","z")
    return term,("a","b","d","e"),tuple("xyzw"),(
        (3,1,1,1),(1,3,1,1),(1,1,3,0),(1,1,0,2))


def main():
    term,rows,cols,g = example()
    solved = complete_from_gram(term,rows,cols,("d",),g)
    d = balanced_deduction(term,rows,cols)
    assert solved.status=="verified" and d.verify() and context_equal(solved.result,d.result)
    print("Partial:",term)
    print("Kernel:",solved.relations)
    print("Difference:",d.difference)
    print("Intersection:",d.intersection)
    print("Inferred star:",d.inferred_star)
    print("Repaired completion:",d.result)
    print("Predicted:",d.completion.predicted)
    print("Column patterns:",d.completion.pattern_tests,"global binary assignments:",2**len(cols))
    print("Typed pullback:",relation_pullback(d.completion).pullback())
    print("Full Gram verified:",solved.actual_gram==g)
    t,rows,cols,g = carry_example()
    carry = carry_deduction(t,rows,cols)
    gd = complete_from_gram(t,rows,cols,rows[2:],g)
    assert gd.status=="verified" and context_equal(carry.result,gd.result)
    print("Carry kernel:",gd.relations,"ranks:",gd.ranks)
    print("Carry completion:",carry.completion.predicted)
    print("Carry typed pullback:",relation_pullback(carry.completion).pullback())


if __name__=="__main__":
    main()
