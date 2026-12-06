"""XX: exact overlap bounds as active category deduction premises.

This extends the finite observation model, not the upstream graph
algebra. Product facts are separate from observed incidence bits.
Only saturation of sound column bounds is used; optional local
kernel projections tighten those bounds without global Gram search.
"""
from dataclasses import dataclass
from itertools import combinations, product
from functools import reduce
from operator import add

from category_equations import from_operator
from .graph_completion import _edges, framed_gram
from .kernel_deduction import KernelDiscovery, discover_kernel, _key
from .masked_deduction import Observation, _append, _diagonal_probe, _formula, _exact_bits, _exact_stars
from .semantics import context_equal
from .transformations import Lattice, LatticeMap


def _pairs(obs):
    return tuple(combinations(obs.rows,2))


def _pair_probe(obs,values,facts,pair,target,retain):
    """Bounds from bit domains and retained facts for this pair.

    These are safe outer bounds, not necessarily attainable jointly.
    Saturation forces every local product to its corresponding bound.
    A product zero alone never forces two unknown bits to zero.
    """
    u,w = pair
    domains = []
    for v in obs.columns:
        a,b = values.get((u,v)),values.get((w,v))
        aa = (0,1) if a is None else (a,)
        bb = (0,1) if b is None else (b,)
        possible = {x*y for x in aa for y in bb}
        key = (u,w,v)
        if key in facts:
            possible.intersection_update((facts[key],))
        if not possible:
            return None,(None,None)
        domains.append((min(possible),max(possible)))
    lo,hi = (sum(x[i] for x in domains) for i in (0,1))
    if not lo<=target<=hi:
        return None,(lo,hi)
    forced,new = [],[]
    if target in (lo,hi):
        for v,(low,high) in zip(obs.columns,domains):
            bit = low if target==lo else high
            a,b = values.get((u,v)),values.get((w,v))
            if retain and low!=high:
                new.append((u,w,v,bit))
            if bit:
                forced.extend((x,v,1) for x in pair if (x,v) not in values)
            else:
                if a==1 and b is None:
                    forced.append((w,v,0))
                if b==1 and a is None:
                    forced.append((u,v,0))
    return (tuple(forced),tuple(new)),(lo,hi)


def _kernel_probe(obs,values,facts,c,max_patterns):
    support = tuple((u,w) for u,w in zip(obs.rows,c) if w)
    labels = {u for u,_ in support}
    forced,tests = [],0
    for v in obs.columns:
        active = tuple(u for u,_ in support if (u,v) not in values)
        if 2**len(active)>max_patterns:
            continue
        fixed = {u:values[u,v] for u,_ in support if (u,v) in values}
        local = tuple((u,w,b) for (u,w,z),b in facts.items()
                      if z==v and u in labels and w in labels)
        choices = []
        for bits in product((0,1),repeat=len(active)):
            tests += 1
            a = dict(fixed)
            a.update(zip(active,bits))
            if (sum(w*a[u] for u,w in support)==0 and
                    all(a[u]*a[w]==b for u,w,b in local)):
                choices.append(bits)
        if not choices:
            return None,tests
        for i,u in enumerate(active):
            if all(x[i]==choices[0][i] for x in choices):
                forced.append((u,v,choices[0][i]))
    return tuple(forced),tests


@dataclass(frozen=True)
class Inference:
    kind: str
    index: int
    forced: tuple | None
    products: tuple = ()
    bounds: tuple = ()
    projection: object = None


def _exact_inference(x):
    from .projection_deduction import ProjectionEvidence, LocalProjection
    def domain(d):
        return type(d) is tuple and all(type(b) is int and b in (0,1) for b in d)
    if (type(x) is not Inference or type(x.kind) is not str or type(x.index) is not int
            or (x.forced is not None and not _exact_bits(x.forced,3))
            or not _exact_bits(x.products,4) or type(x.bounds) is not tuple
            or any(v is not None and type(v) is not int for v in x.bounds)):
        return False
    p=x.projection
    if p is None:
        return True
    if (type(p) is not ProjectionEvidence or type(p.pair) is not tuple
            or type(p.target) is not int or type(p.local) is not tuple
            or any(type(rows) is not tuple or any(type(row) is not tuple
                or len(row)!=2 or not domain(row[1]) for row in rows)
                for rows in (p.prior,p.domains))):
        return False
    return all(type(a) is LocalProjection and type(a.relation) is int
               and type(a.support) is tuple and _exact_bits(a.observed,2)
               and _exact_bits(a.products,3) and type(a.tests) is int
               and (a.choices is None or (type(a.choices) is tuple
                    and all(domain(row) for row in a.choices)))
               and (a.domain is None or domain(a.domain)) for a in p.local)


def _choose(obs,values,facts,selected,g,r,max_patterns,diagonal,mode):
    tests,diags,pairs,probes = 0,0,0,0
    for i,rel in enumerate(selected):
        forced,n = _kernel_probe(obs,values,facts,rel.coefficients,max_patterns)
        tests += n
        if forced is None or forced:
            return Inference("kernel",i,forced),tests,diags,pairs,probes
    if diagonal:
        for i in range(len(obs.rows)):
            diags += 1
            forced = _diagonal_probe(obs,values,i,g[i][i]-r)
            if forced is None or forced:
                return Inference("diagonal",i,forced),tests,diags,pairs,probes
    if mode!="off":
        for i,pair in enumerate(_pairs(obs)):
            u,w = (obs.rows.index(x) for x in pair)
            pairs += 1
            evidence = None
            if mode=="projected":
                from .projection_deduction import projected_pair
                change,bounds,evidence,n = projected_pair(
                    obs,values,facts,pair,g[u][w],selected,max_patterns)
                probes += n
            else:
                change,bounds = _pair_probe(obs,values,facts,pair,g[u][w],mode=="relational")
            if change is None:
                return Inference("overlap",i,None,bounds=bounds,projection=evidence),tests,diags,pairs,probes
            forced,new = change
            if forced or new:
                return Inference("overlap",i,forced,new,bounds,evidence),tests,diags,pairs,probes
    return None,tests,diags,pairs,probes


def _construct(obs,values,facts,choice,selected):
    """Construct positive category stars using only prior named classes.

    A retained product class is a certified premise, not a hidden
    output incidence. All constructed edges are independently checked.
    """
    kind,i,forced = choice.kind,choice.index,choice.forced
    if kind=="overlap" and choice.projection is not None:
        from .projection_deduction import projected_stars
        return projected_stars(obs,values,_pairs(obs)[i],choice)
    if kind=="diagonal" or (kind=="kernel" and not facts):
        return _formula(obs,values,kind,i,forced,selected)
    _,_,C = from_operator(obs.term.operator)
    cols = obs.columns
    domains = {u:{v for v in cols if (u,v) in values} for u in obs.rows}
    positives = {u:{v for v in cols if values.get((u,v))==1} for u in obs.rows}
    stars,labels,cells = [],[],0
    if kind=="kernel":
        support = tuple(u for u,w in zip(obs.rows,selected[i].coefficients) if w)
        pairs = tuple(p for p in _pairs(obs) if set(p)<=set(support)
                      and any((p[0],p[1],v) in facts for v in cols))

    def root(u,ns):
        return C(u)*C(*(v for v in cols if v in ns))

    for u in obs.rows:
        expected = {v for a,v,b in forced if a==u and b}
        if not expected:
            continue
        universe = root(u,cols)
        if kind=="overlap":
            a,b = _pairs(obs)[i]
            other = b if u==a else a
            # If the partner is fully observed, the upper-saturation
            # region is its positive star minus the target known domain.
            if domains[other]==set(cols):
                candidate = root(u,positives[other])-root(u,domains[u])
                if _edges(candidate)==frozenset((u,v) for v in expected):
                    star,label = candidate,"overlap-difference"
                else:
                    star = None
            else:
                star = None
            if star is None:
                # A product one is possible exactly outside both
                # known-zero classes and the certified product-zero
                # class. Upper saturation forces all these products.
                za = root(u,domains[a])-root(u,positives[a])
                zb = root(u,domains[b])-root(u,positives[b])
                excluded = za+zb+root(u,domains[u])
                zeros = {v for v in cols if facts.get((a,b,v))==0}
                if zeros:
                    excluded = excluded+root(u,zeros)
                star,label = universe-excluded,"overlap-upper"
            cells += 1
        else:
            def signature(v):
                return (tuple(values.get((a,v)) for a in support),
                        tuple(facts.get((a,b,v)) for a,b in pairs))
            keys = tuple(dict.fromkeys(signature(v) for v in cols if v in expected))
            parts = []
            for bits,products in keys:
                exclusions = []
                for a,b in zip(support,bits):
                    known,yes = root(u,domains[a]),root(u,positives[a])
                    if b is None:
                        exclusions.append(known)
                    elif b:
                        exclusions.append(universe-yes)
                    else:
                        exclusions.extend((universe-known,yes))
                for (a,b),bit in zip(pairs,products):
                    # These classes come from facts at the previous
                    # prefix, never from a newly inferred output.
                    cls = {v for v in cols if facts.get((a,b,v))==bit}
                    exclusions.append(universe-root(u,cls))
                parts.append(universe-reduce(add,exclusions) if exclusions else universe)
                cells += 1
            star,label = reduce(add,parts),"product-signature"
        if _edges(star)!=frozenset((u,v) for v in expected):
            raise AssertionError("Overlap formula disagrees with certified bits")
        stars.append((u,star))
        labels.append(label)
    return tuple(stars),tuple(labels),cells


@dataclass(frozen=True)
class OverlapStep:
    inference: Inference
    stars: tuple
    labels: tuple
    raw: object
    result: object


@dataclass(frozen=True)
class OverlapProgram:
    observation: object
    discovery: object
    kernel_mode: str
    overlap_mode: str
    diagonal: bool
    max_patterns: int
    steps: tuple
    status: str
    pattern_tests: int
    diagonal_tests: int
    pair_tests: int
    formula_cells: int
    projection_tests: int
    conflict: Inference | None = None

    @property
    def selected(self):
        return self.discovery.raw if self.kernel_mode=="raw" else tuple(
            sorted(self.discovery.candidates,key=_key))

    @property
    def result(self):
        if self.status!="verified":
            return None
        return self.steps[-1].result if self.steps else self.observation.term

    @property
    def known_after(self):
        values = self.observation.initial()
        for step in self.steps:
            values.update({(u,v):b for u,v,b in step.inference.forced})
        return values

    @property
    def products_after(self):
        return {(u,w,v):b for step in self.steps for u,w,v,b in step.inference.products}

    def verify(self):
        try:
            return self._verify()
        except (ValueError,TypeError,AttributeError,IndexError,KeyError,ArithmeticError):
            return False

    def _verify(self):
        if (type(self.observation) is not Observation or type(self.discovery) is not KernelDiscovery
                or type(self.steps) is not tuple
                or any(type(x) is not str for x in (self.kernel_mode,self.overlap_mode,self.status))
                or any(type(x) is not int or x<0 for x in (self.pattern_tests,self.diagonal_tests,
                     self.pair_tests,self.formula_cells,self.projection_tests))
                or (self.conflict is not None and not _exact_inference(self.conflict))
                or any(type(s) is not OverlapStep or not _exact_inference(s.inference)
                       or not _exact_stars(s.stars,s.labels) for s in self.steps)):
            return False
        obs,g,r = self.observation,self.discovery.gram,self.discovery.regularizer
        if (self.kernel_mode not in ("raw","pool")
                or self.overlap_mode not in ("off","bits","relational","projected")
                or type(self.diagonal) is not bool
                or type(self.max_patterns) is not int or self.max_patterns<1
                or len(g)!=len(obs.rows) or not self.discovery.verify()):
            return False
        values,facts = obs.initial(),{}
        before = obs.term
        counts = [0,0,0,0,0]
        for s in self.steps:
            choice,n,d,p,q = _choose(obs,values,facts,self.selected,g,r,
                                   self.max_patterns,self.diagonal,self.overlap_mode)
            counts[0]+=n; counts[1]+=d; counts[2]+=p; counts[4]+=q
            if choice!=s.inference or choice.forced is None or not (choice.forced or choice.products):
                return False
            stars,labels,k = _construct(obs,values,facts,choice,self.selected)
            counts[3]+=k
            if (labels!=s.labels or len(stars)!=len(s.stars)
                    or any(u!=w or not context_equal(x,y)
                           for (u,x),(w,y) in zip(stars,s.stars))):
                return False
            raw,result = _append(before,s.stars)
            if not context_equal(raw,s.raw) or not context_equal(result,s.result):
                return False
            expected = _edges(before)|frozenset((u,v) for u,v,b in choice.forced if b)
            if (_edges(result)!=expected or result.operator is not obs.term.operator
                    or result.sinks!=obs.term.sinks or result.sources!=obs.term.sources):
                return False
            values.update({(u,v):b for u,v,b in choice.forced})
            facts.update({(u,w,v):b for u,w,v,b in choice.products})
            actual = _edges(result)
            if any(int(p in actual)!=b for p,b in values.items()):
                return False
            before = result
        choice,n,d,p,q = _choose(obs,values,facts,self.selected,g,r,
                               self.max_patterns,self.diagonal,self.overlap_mode)
        counts[0]+=n; counts[1]+=d; counts[2]+=p; counts[4]+=q
        if tuple(counts)!=(self.pattern_tests,self.diagonal_tests,self.pair_tests,self.formula_cells,self.projection_tests):
            return False
        if choice is not None:
            return choice.forced is None and self.status=="infeasible" and self.conflict==choice
        if self.conflict is not None:
            return False
        if len(values)!=len(obs.frame):
            return self.status=="stalled"
        # Independent final check includes every retained product fact.
        if any(values[u,v]*values[w,v]!=b for (u,w,v),b in facts.items()):
            return False
        return self.status==("verified" if framed_gram(before,obs.rows,obs.columns,r)==g
                             else "inconsistent_gram")

    def metric_certificate(self):
        if self.status!="verified" or not self.verify():
            raise ValueError("Expected verified overlap program")
        c = self.discovery.basis
        if not c:
            return None
        r = self.discovery.regularizer
        h = tuple(tuple(r*sum(x*y for x,y in zip(a,b)) for b in c) for a in c)
        matrix = tuple(tuple(v[i] for v in c) for i in range(len(self.observation.rows)))
        actual = framed_gram(self.result,self.observation.rows,self.observation.columns,r)
        mapping = LatticeMap(Lattice("kernel-basis",h),Lattice("frame",actual),matrix)
        if not mapping.is_isometric_embedding:
            raise AssertionError("Independent kernel metric failed")
        return mapping

    def pair_certificate(self,i,j):
        """Typed inclusion of a two-row target principal Gram block."""
        if self.status!="verified" or not self.verify():
            raise ValueError("Expected verified overlap program")
        n = len(self.observation.rows)
        if type(i) is not int or type(j) is not int or not 0<=i<j<n:
            raise ValueError("Expected two ordered distinct row indices")
        g,r = self.discovery.gram,self.discovery.regularizer
        actual = framed_gram(self.result,self.observation.rows,self.observation.columns,r)
        h = tuple(tuple(g[a][b] for b in (i,j)) for a in (i,j))
        matrix = tuple((int(k==i),int(k==j)) for k in range(n))
        mapping = LatticeMap(Lattice("pair",h),Lattice("frame",actual),matrix)
        if not mapping.is_isometric_embedding:
            raise AssertionError("Independent pair metric failed")
        return mapping


def solve_overlap(obs,gram,regularizer=1,*,overlap_mode="relational",kernel_mode="raw",
                  diagonal=True,max_patterns=256,radius=2,max_combinations=128):
    """Matched off/bits/relational/projected controls.

    The per-column kernel pattern cap is unchanged; pair bounds are
    computed analytically, optionally tightened by local enumeration.
    Projection tests separately count every examined support pattern.
    Pair tests count row-pair scans, not operations or wall time. Every step makes
    progress in bits or retained product facts, hence terminates.
    """
    if type(obs) is not Observation:
        raise ValueError("Expected an actual observation")
    values,facts = obs.initial(),{}
    if (overlap_mode not in ("off","bits","relational","projected") or kernel_mode not in ("raw","pool")
            or type(diagonal) is not bool or type(max_patterns) is not int or max_patterns<1):
        raise ValueError("Invalid overlap mode or pattern cap")
    discovery = discover_kernel(gram,regularizer,radius=radius,
                                max_combinations=0 if kernel_mode=="raw" else max_combinations)
    g,r = discovery.gram,discovery.regularizer
    if len(g)!=len(obs.rows):
        raise ValueError("Gram dimension must match row frame")
    selected = discovery.raw if kernel_mode=="raw" else tuple(sorted(discovery.candidates,key=_key))
    before = obs.term
    steps,counts,conflict = [],[0,0,0,0,0],None
    while True:
        choice,n,d,p,q = _choose(obs,values,facts,selected,g,r,max_patterns,diagonal,overlap_mode)
        counts[0]+=n; counts[1]+=d; counts[2]+=p; counts[4]+=q
        if choice is None:
            status = ("stalled" if len(values)!=len(obs.frame) else
                      "verified" if framed_gram(before,obs.rows,obs.columns,r)==g else
                      "inconsistent_gram")
            break
        if choice.forced is None:
            status,conflict = "infeasible",choice
            break
        stars,labels,k = _construct(obs,values,facts,choice,selected)
        counts[3]+=k
        raw,result = _append(before,stars)
        steps.append(OverlapStep(choice,stars,labels,raw,result))
        values.update({(u,v):b for u,v,b in choice.forced})
        facts.update({(u,w,v):b for u,w,v,b in choice.products})
        before = result
    out = OverlapProgram(obs,discovery,kernel_mode,overlap_mode,diagonal,max_patterns,
                         tuple(steps),status,*counts,conflict)
    if not out.verify():
        raise AssertionError("Overlap proof replay failed")
    return out
