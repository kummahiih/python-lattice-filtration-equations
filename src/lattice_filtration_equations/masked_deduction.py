"""Partially observed category equations with exact Gram premises.

The mask is external epistemic information, not a change to graph
semantics. A missing frozen edge is a known zero only inside the mask.
Kernel relations are certified by XVI; exact Gram diagonals can force
bits across columns. A stalled prefix never exposes a complete graph.
"""
from dataclasses import dataclass
from itertools import product
from math import prod
from functools import reduce
from operator import add

from category_equations import Category, Identity, Zero, from_operator
from .graph_completion import _edges, _restore_boundary, framed_gram
from .kernel_deduction import KernelDiscovery, discover_kernel, _key, _metric
from .semantics import check_atom, context_equal
from .transformations import Lattice, LatticeMap


@dataclass(frozen=True)
class Observation:
    term: object
    rows: tuple
    columns: tuple
    known: frozenset

    def initial(self):
        rows,cols = self.rows,self.columns
        if (type(rows) is not tuple or type(cols) is not tuple
                or not rows or not cols or len(set(rows))!=len(rows)
                or len(set(cols))!=len(cols)
                or any(isinstance(v,Category) for v in rows+cols)
                or not isinstance(self.term,Category)
                or type(self.term) in (Identity,Zero)):
            raise ValueError("Expected ordinary term and distinct nonempty frame")
        frame = frozenset(product(rows,cols))
        if type(self.known) is not frozenset or not self.known<=frame:
            raise ValueError("Observation mask must be a frozenset of frame pairs")
        edges = _edges(self.term)
        for v in self.term.sinks | self.term.sources:
            check_atom(v,self.term.operator)
        for u,v in edges:
            check_atom(u,self.term.operator)
            check_atom(v,self.term.operator)
            if u in rows and (u,v) not in self.known:
                raise ValueError("Every frozen edge of a frame row must be observed")
        return {p:int(p in edges) for p in self.known}

    @property
    def frame(self):
        return tuple(product(self.rows,self.columns))


def observe(term,rows,columns,known):
    out = Observation(term,tuple(rows),tuple(columns),frozenset(known))
    out.initial()
    return out


def _exact_bits(records,width):
    """Frozen finite incidence or product records, with native binary bits."""
    return (type(records) is tuple and all(type(x) is tuple and len(x)==width
            and type(x[-1]) is int and x[-1] in (0,1) for x in records))


def _exact_stars(stars,labels):
    return (type(stars) is tuple and all(type(x) is tuple and len(x)==2
            and isinstance(x[1],Category) for x in stars)
            and type(labels) is tuple and all(type(x) is str for x in labels))


def _positive(values,u,columns):
    return tuple(v for v in columns if values.get((u,v))==1)


def _relation_probe(obs,values,c,max_patterns):
    """Enumerate only unobserved support bits, separately per column.

    Return consensus bits even if the remaining local patterns are
    ambiguous. A wider column is skipped, never guessed.
    """
    forced,tests = [],0
    support = tuple((u,w) for u,w in zip(obs.rows,c) if w)
    for v in obs.columns:
        active = tuple((u,w) for u,w in support if (u,v) not in values)
        if 2**len(active)>max_patterns:
            continue
        rhs = -sum(w*values[u,v] for u,w in support if (u,v) in values)
        choices = []
        for bits in product((0,1),repeat=len(active)):
            tests += 1
            if sum(w*b for (_,w),b in zip(active,bits))==rhs:
                choices.append(bits)
        if not choices:
            return None,tests
        for i,(u,_) in enumerate(active):
            if all(bits[i]==choices[0][i] for bits in choices):
                forced.append((u,v,choices[0][i]))
    return tuple(forced),tests


def _diagonal_probe(obs,values,i,count):
    u = obs.rows[i]
    ones = sum(values.get((u,v))==1 for v in obs.columns)
    missing = tuple(v for v in obs.columns if (u,v) not in values)
    remaining = count-ones
    if not 0<=remaining<=len(missing):
        return None
    if remaining==0 or remaining==len(missing):
        return tuple((u,v,int(remaining>0)) for v in missing)
    return ()


def _choose(obs,values,selected,gram,r,max_patterns,diagonal):
    tests,diags = 0,0
    for i,rel in enumerate(selected):
        forced,n = _relation_probe(obs,values,rel.coefficients,max_patterns)
        tests += n
        if forced is None or forced:
            return ("kernel",i,forced),tests,diags
    if diagonal:
        for i in range(len(obs.rows)):
            diags += 1
            forced = _diagonal_probe(obs,values,i,gram[i][i]-r)
            if forced is None or forced:
                return ("diagonal",i,forced),tests,diags
    return None,tests,diags


def _formula(obs,values,kind,index,forced,selected):
    """Construct actual stars from the previous observation state.

    For a=b+d, use a restricted re-rooted difference where the other
    two bits are known. Otherwise use three-state signature cells.
    No leaf names a destination because its hidden output is one.
    """
    _,_,C = from_operator(obs.term.operator)
    cols = obs.columns
    positives = {u:{v for v in cols if values.get((u,v))==1} for u in obs.rows}
    domains = {u:{v for v in cols if (u,v) in values} for u in obs.rows}
    stars,labels,cells = [],[],0
    coeff = selected[index].coefficients if kind=="kernel" else ()
    support = tuple(u for u,w in zip(obs.rows,coeff) if w)

    def root(u,ns):
        return C(u)*C(*(v for v in cols if v in ns))

    for u in obs.rows:
        expected = {v for a,v,b in forced if a==u and b}
        if not expected:
            continue
        universe = root(u,set(cols))
        if kind=="diagonal":
            star = universe-root(u,domains[u])
            label = "cardinality-complement"
            cells += 1
        else:
            star = None
            # Normalize sign so a has weight +1, the other two -1.
            for sign in (1,-1):
                pos = tuple(a for a,w in zip(obs.rows,coeff) if sign*w==1)
                neg = tuple(a for a,w in zip(obs.rows,coeff) if sign*w==-1)
                if len(support)==3 and len(pos)==1 and len(neg)==2 and u in neg:
                    a = pos[0]
                    b = next(x for x in neg if x!=u)
                    region = (domains[a]&domains[b])-domains[u]
                    candidate = root(u,positives[a]&region)-root(u,positives[b]&region)
                    if _edges(candidate)==frozenset((u,v) for v in expected):
                        star,label = candidate,"masked-difference"
                        cells += 1
                        break
            if star is None:
                # A signature records all support rows as positive,
                # negative or unknown. Every column in a class has the
                # same feasible patterns, hence the same forced bits.
                signatures = tuple(dict.fromkeys(
                    tuple(values.get((a,v)) for a in support)
                    for v in cols if v in expected))
                parts = []
                for signature in signatures:
                    exclusions = []
                    for a,b in zip(support,signature):
                        known = root(u,domains[a])
                        yes = root(u,positives[a])
                        if b is None:
                            exclusions.append(known)
                        elif b==1:
                            exclusions.append(universe-yes)
                        else:
                            exclusions.extend((universe-known,yes))
                    cell = universe-reduce(add,exclusions) if exclusions else universe
                    parts.append(cell)
                    cells += 1
                star,label = reduce(add,parts),"masked-signature"
        if _edges(star)!=frozenset((u,v) for v in expected):
            raise AssertionError("Masked formula does not match forced positives")
        stars.append((u,star))
        labels.append(label)
    return tuple(stars),tuple(labels),cells


@dataclass(frozen=True)
class MaskedStep:
    kind: str
    index: int
    forced: tuple
    stars: tuple
    labels: tuple
    raw: object
    result: object


def _append(before,stars):
    raw = reduce(add,(s for _,s in stars),before)
    return raw,_restore_boundary(raw,before) if stars else before


@dataclass(frozen=True)
class MaskedProgram:
    observation: Observation
    discovery: object
    mode: str
    diagonal: bool
    max_patterns: int
    steps: tuple
    status: str
    pattern_tests: int
    diagonal_tests: int
    formula_cells: int
    conflict: tuple | None = None

    @property
    def selected(self):
        if self.mode=="raw":
            return self.discovery.raw
        return tuple(sorted(self.discovery.candidates,key=_key))

    @property
    def result(self):
        if self.status!="verified":
            return None
        return self.steps[-1].result if self.steps else self.observation.term

    @property
    def known_after(self):
        values = self.observation.initial()
        for step in self.steps:
            values.update({(u,v):b for u,v,b in step.forced})
        return values

    def verify(self):
        """Replay the schedule, arithmetic, syntax, observations and outcome."""
        try:
            return self._verify()
        except (ValueError,TypeError,AttributeError,IndexError,KeyError,ArithmeticError):
            return False

    def _verify(self):
        if (type(self.observation) is not Observation or type(self.discovery) is not KernelDiscovery
                or type(self.steps) is not tuple or type(self.mode) is not str
                or type(self.status) is not str
                or any(type(x) is not int or x<0 for x in
                       (self.pattern_tests,self.diagonal_tests,self.formula_cells))
                or (self.conflict is not None and
                    (type(self.conflict) is not tuple or len(self.conflict)!=2
                     or type(self.conflict[0]) is not str or type(self.conflict[1]) is not int))):
            return False
        for step in self.steps:
            if (type(step) is not MaskedStep or type(step.kind) is not str
                    or type(step.index) is not int or not _exact_bits(step.forced,3)
                    or not _exact_stars(step.stars,step.labels)):
                return False
        obs,g,r = self.observation,self.discovery.gram,self.discovery.regularizer
        if (self.mode not in ("raw","pool") or type(self.diagonal) is not bool
                or type(self.max_patterns) is not int or self.max_patterns<1
                or len(g)!=len(obs.rows) or not self.discovery.verify()):
            return False
        values = obs.initial()
        before = obs.term
        selected = self.selected
        tests,diags,cells = 0,0,0
        for step in self.steps:
            choice,n,m = _choose(obs,values,selected,g,r,self.max_patterns,self.diagonal)
            tests += n
            diags += m
            if choice!=(step.kind,step.index,step.forced) or not step.forced:
                return False
            stars,labels,k = _formula(obs,values,*choice,selected)
            cells += k
            if (labels!=step.labels or len(stars)!=len(step.stars)
                    or any(u!=v or not context_equal(s,t)
                           for (u,s),(v,t) in zip(stars,step.stars))):
                return False
            raw,result = _append(before,step.stars)
            if not context_equal(raw,step.raw) or not context_equal(result,step.result):
                return False
            # Independent edge/interface check, not just syntax replay.
            expected = _edges(before)|frozenset((u,v) for u,v,b in step.forced if b)
            if (_edges(result)!=expected or result.operator is not obs.term.operator
                    or result.sinks!=obs.term.sinks or result.sources!=obs.term.sources):
                return False
            values.update({(u,v):b for u,v,b in step.forced})
            if any(int(p in _edges(result))!=b for p,b in values.items()):
                return False
            before = result
        choice,n,m = _choose(obs,values,selected,g,r,self.max_patterns,self.diagonal)
        tests += n
        diags += m
        if (tests,diags,cells)!=(self.pattern_tests,self.diagonal_tests,self.formula_cells):
            return False
        if choice is not None:
            return choice[2] is None and self.status=="infeasible" and self.conflict==choice[:2]
        if self.conflict is not None:
            return False
        if len(values)!=len(obs.frame):
            return self.status=="stalled"
        return self.status==("verified" if framed_gram(before,obs.rows,obs.columns,r)==g
                             else "inconsistent_gram")

    def metric_certificate(self):
        """Independent raw-kernel typed inclusion; None for rank zero."""
        if self.status!="verified" or not self.verify():
            raise ValueError("Expected verified masked Gram program")
        c = self.discovery.basis
        if not c:
            return None
        r = self.discovery.regularizer
        h = tuple(tuple(r*sum(x*y for x,y in zip(a,b)) for b in c) for a in c)
        matrix = tuple(tuple(v[i] for v in c) for i in range(len(self.observation.rows)))
        actual = framed_gram(self.result,self.observation.rows,self.observation.columns,r)
        mapping = LatticeMap(Lattice("kernel-basis",h),Lattice("frame",actual),matrix)
        if not mapping.is_isometric_embedding:
            raise AssertionError("Independent masked metric certificate failed")
        return mapping


def solve_masked(obs,gram,regularizer=1,*,mode="raw",diagonal=True,
                 max_patterns=256,radius=2,max_combinations=128):
    """Greedy consensus propagation with optional Gram cardinality premises.

    The pattern cap is per column per premise. It is not a global time
    or memory cap. All premises are rescanned after every forced step.
    """
    if type(obs) is not Observation:
        raise ValueError("Expected an actual observation")
    values = obs.initial()
    if mode not in ("raw","pool") or type(diagonal) is not bool:
        raise ValueError("Expected raw/pool and Boolean diagonal option")
    if type(max_patterns) is not int or max_patterns<1:
        raise ValueError("Expected positive pattern cap")
    discovery = discover_kernel(gram,regularizer,radius=radius,
                                max_combinations=0 if mode=="raw" else max_combinations)
    g,r = discovery.gram,discovery.regularizer
    if len(g)!=len(obs.rows):
        raise ValueError("Gram dimension must match row frame")
    selected = discovery.raw if mode=="raw" else tuple(sorted(discovery.candidates,key=_key))
    before = obs.term
    steps = []
    tests,diags,cells = 0,0,0
    conflict = None
    while True:
        choice,n,m = _choose(obs,values,selected,g,r,max_patterns,diagonal)
        tests += n
        diags += m
        if choice is None:
            if len(values)!=len(obs.frame):
                status = "stalled"
            else:
                status = "verified" if framed_gram(before,obs.rows,obs.columns,r)==g else "inconsistent_gram"
            break
        kind,index,forced = choice
        if forced is None:
            status,conflict = "infeasible",(kind,index)
            break
        stars,labels,k = _formula(obs,values,kind,index,forced,selected)
        cells += k
        raw,result = _append(before,stars)
        steps.append(MaskedStep(kind,index,forced,stars,labels,raw,result))
        values.update({(u,v):b for u,v,b in forced})
        before = result
    out = MaskedProgram(obs,discovery,mode,diagonal,max_patterns,tuple(steps),
                        status,tests,diags,cells,conflict)
    if not out.verify():
        raise AssertionError("Masked program replay failed")
    return out


@dataclass(frozen=True)
class Enumeration:
    status: str
    count: int | None
    tests: int
    positives: frozenset | None = None


def kernel_control(obs,discovery,*,max_patterns=256):
    """Independent simultaneous column enumeration of the whole kernel."""
    if type(obs) is not Observation or type(discovery) is not KernelDiscovery:
        raise ValueError("Expected actual observation and kernel evidence")
    values = obs.initial()
    if (type(max_patterns) is not int or max_patterns<1
            or len(discovery.gram)!=len(obs.rows) or not discovery.verify()):
        raise ValueError("Invalid kernel control premises")
    counts,tests,positive = [],0,set()
    for v in obs.columns:
        missing = tuple(u for u in obs.rows if (u,v) not in values)
        if 2**len(missing)>max_patterns:
            return Enumeration("width_limited",None,tests)
        choices = []
        for bits in product((0,1),repeat=len(missing)):
            tests += 1
            column = dict(zip(missing,bits))
            column.update({u:values[u,v] for u in obs.rows if (u,v) in values})
            if all(sum(w*column[u] for u,w in zip(obs.rows,c))==0 for c in discovery.basis):
                choices.append(column)
        counts.append(len(choices))
        if len(choices)==1:
            positive.update((u,v) for u,b in choices[0].items() if b)
    count = prod(counts)
    return Enumeration("unique" if count==1 else "infeasible" if count==0 else "ambiguous",
                       count,tests,frozenset(positive) if count==1 else None)


def full_gram_control(obs,gram,regularizer=1,*,max_assignments=4096):
    """Small exhaustive full-Gram oracle; no kernel or category formula search."""
    if type(obs) is not Observation:
        raise ValueError("Expected an actual observation")
    values = obs.initial()
    g,_ = _metric(gram,regularizer)
    if (len(g)!=len(obs.rows) or type(max_assignments) is not int or max_assignments<1):
        raise ValueError("Invalid full Gram control")
    missing = tuple(p for p in obs.frame if p not in values)
    if 2**len(missing)>max_assignments:
        return Enumeration("budget_limited",None,0)
    count,tests,positive = 0,0,None
    for bits in product((0,1),repeat=len(missing)):
        tests += 1
        a = dict(values)
        a.update(zip(missing,bits))
        actual = tuple(tuple(sum(a[u,v]*a[w,v] for v in obs.columns)
                             +regularizer*int(i==j) for j,w in enumerate(obs.rows))
                       for i,u in enumerate(obs.rows))
        if actual==g:
            count += 1
            positive = frozenset(p for p,b in a.items() if b)
    return Enumeration("unique" if count==1 else "infeasible" if count==0 else "ambiguous",
                       count,tests,positive if count==1 else None)
