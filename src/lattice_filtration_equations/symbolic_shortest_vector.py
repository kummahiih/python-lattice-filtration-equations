"""Illustrated, bounded symbolic SVP proposals with global geometric evidence.

Category edges select signed coordinate units; a separate interpretation
adds these vectors. Category addition itself remains graph union.
"""
from dataclasses import dataclass
from itertools import islice
from category_equations import Category,from_operator
from .transformations import Lattice
from .euclidean_minima import distance_squared
from .length_synthesis import synthesize_lengths
from .length_refinement import RefinementCertificate,refine_lengths


def symbolic_vector_candidates(lattice,labels,term):
    """Freeze signed unit-to-candidate connections as integral vectors."""
    if type(lattice) is not Lattice or not 2<=lattice.rank<=4:
        raise ValueError("Illustrated search supports ranks 2 through 4")
    n = lattice.rank
    labels = tuple(islice(labels,n+1))
    if (len(labels)!=n or any(type(a) is not str or not a for a in labels)
            or len(set(labels))!=n):
        raise ValueError("Expected distinct nonempty basis names")
    if not isinstance(term,Category) or term.is_identity() or term.is_zero():
        raise ValueError("Expected ordinary candidate graph")
    signed = {sign+a:(i,k) for i,a in enumerate(labels)
              for sign,k in (("+",1),("-",-1))}
    rows = {}
    seen = set()
    for count,e in enumerate(islice(term.operations,1025),1):
        # The cap bounds raw inspected records, not only distinct edges:
        # a duplicated prefix must never hide an uninspected suffix.
        if count>1024:
            raise ValueError("Candidate edge budget exceeded")
        a,b = e.source,e.sink
        if (a not in signed or type(b) is not str or not b or b in signed
                or e.operator is not term.operator):
            raise ValueError("Expected a signed basis-to-candidate connection")
        if (a,b) in seen:
            continue
        seen.add((a,b))
        if b not in rows:
            rows[b] = [0]*n
            if len(rows)>128:
                raise ValueError("Candidate count exceeds budget")
        i,k = signed[a]
        rows[b][i] += k
    if not rows or any(not any(v) for v in rows.values()):
        raise ValueError("Every candidate must be nonzero")
    if not (set(term.sinks)|set(term.sources))<=(signed.keys()|rows.keys()):
        raise ValueError("Unassigned exposed label")
    return tuple((a,tuple(v)) for a,v in sorted(rows.items()))


def _best(lattice,candidates):
    n = lattice.rank
    if type(candidates) is not tuple or not 1<=len(candidates)<=128:
        raise ValueError("Expected frozen candidates")
    names = set()
    values = []
    for item in candidates:
        if type(item) is not tuple or len(item)!=2:
            raise ValueError("Expected immutable candidate records")
        a,v = item
        if (type(a) is not str or not a or a in names or type(v) is not tuple
                or len(v)!=n or not any(v) or any(type(x) is not int or abs(x)>1 for x in v)):
            raise ValueError("Invalid signed-unit candidate")
        names.add(a)
        values.append((distance_squared(lattice,v,(0,)*n),a,v))
    return min(values)


@dataclass(frozen=True)
class VectorSearchResult:
    lattice: Lattice
    candidates: tuple
    selected: str
    vector: tuple
    certificate: RefinementCertificate

    @property
    def squared_length(self):
        return distance_squared(self.lattice,self.vector,(0,)*self.lattice.rank)

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        """Return global lower bound and attained proposal upper bound."""
        if type(self.lattice) is not Lattice or not 2<=self.lattice.rank<=4:
            raise ValueError("Invalid lattice")
        q,a,v = _best(self.lattice,self.candidates)
        if (type(self.selected) is not str or type(self.vector) is not tuple
                or any(type(x) is not int for x in self.vector)
                or (self.selected,self.vector)!=(a,v)):
            raise ValueError("Selected vector is not the least proposal")
        if type(self.certificate) is not RefinementCertificate:
            raise TypeError("Expected raw refinement certificate")
        state = self.certificate.check(max_entries=max_entries,max_bits=max_bits)
        if state.lattice!=self.lattice or state.intervals[0].lower>q:
            raise ValueError("Incompatible geometric proof")
        return state.intervals[0].lower,q

    @property
    def exact(self):
        lo,hi = self.check()
        return lo==hi

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        try:
            self.check(max_entries=max_entries,max_bits=max_bits)
            return True
        except (ValueError,TypeError,ArithmeticError,AttributeError,KeyError):
            return False


def symbolic_shortest_vector(lattice,labels,term,*,max_entries=4096,max_bits=1_000_000):
    """Select the shortest symbolic proposal, certify if global bounds meet."""
    candidates = symbolic_vector_candidates(lattice,labels,term)
    q,a,v = _best(lattice,candidates)
    budget = dict(max_entries=max_entries,max_bits=max_bits)
    root = synthesize_lengths(lattice,suggestions=(x for _,x in candidates),**budget)
    proof = refine_lengths((root.certificate,),**budget)
    result = VectorSearchResult(lattice,candidates,a,v,proof)
    result.check(**budget)
    return result


def vector_examples():
    """Same signed candidate equation in two different Gram metrics."""
    _,_,C = from_operator(lambda a,b:None)
    term = C("+a")*C("a")+C("+b")*C("b")+C("+a","-b")*C("difference")
    return tuple(symbolic_shortest_vector(Lattice(name,G),("a","b"),term)
                 for name,G in (("oblique",((5,6),(6,8))),("hexagonal",((2,1),(1,2)))))


def main():
    for result in vector_examples():
        lo,hi = result.check()
        print(result.lattice.name,result.selected,result.vector,
              "squared interval:",lo,hi,"exact:",result.exact)


if __name__=="__main__":
    main()
