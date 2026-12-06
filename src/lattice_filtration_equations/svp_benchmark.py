"""CVI: reproducible rank-two toy SVP comparison, not a cryptographic benchmark."""
import argparse
from contextlib import ExitStack
from dataclasses import dataclass,asdict
from fractions import Fraction as F
import gc
import importlib
import json
import platform
from statistics import median
from time import perf_counter_ns
import tracemalloc
from unittest.mock import patch

from category_equations import from_operator
from .transformations import Lattice
from .euclidean_minima import distance_squared,_box,_points,_integer_rows,_exact_values
from .symbolic_shortest_vector import symbolic_shortest_vector
from .lightweight_svp import lightweight_shortest_vector


def _rank2(L):
    if type(L) is not Lattice or L.rank!=2:
        raise ValueError("Expected a rank-two Euclidean lattice")


def _norm(L,v):
    return distance_squared(L,v,(0,0))


@dataclass(frozen=True)
class EnumerationResult:
    lattice: Lattice
    pair_seed: bool
    vector: tuple
    squared_length: F
    box: tuple
    candidates: int
    norm_evaluations: int

    def verify(self,*,max_candidates=100_000):
        try:
            return (_exact_values(self.vector,(int,)) and type(self.squared_length) in (int,F)
                    and _integer_rows(self.box) and type(self.candidates) is int
                    and type(self.norm_evaluations) is int
                    and self==enumerate_shortest(self.lattice,pair_seed=self.pair_seed,
                                                 max_candidates=max_candidates))
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def enumerate_shortest(L,*,pair_seed=False,max_candidates=100_000):
    """Streaming exact SVP-only box enumeration, with optional signed-pair seed.

    Same metric and objective as the other methods, no higher minima work.
    """
    _rank2(L)
    if type(pair_seed) is not bool:
        raise ValueError("Expected Boolean pair seed flag")
    seeds = ((1,0),(0,1))+(((1,1),(1,-1)) if pair_seed else ())
    best,v = min((_norm(L,x),x) for x in seeds)
    evaluations = len(seeds)
    box,count = _box(L,(F(0),F(0)),best,max_candidates)
    for x in _points(box):
        if next((a for a in x if a),0)<=0:
            continue
        q = _norm(L,x)
        evaluations += 1
        if (q,x)<(best,v):
            best,v = q,x
    return EnumerationResult(L,pair_seed,v,best,box,count,evaluations)


def _inner(L,a,b):
    return sum((a[i]*L.gram[i][j]*b[j] for i in range(2) for j in range(2)),F(0))


@dataclass(frozen=True)
class GaussResult:
    lattice: Lattice
    vector: tuple
    complement: tuple
    squared_length: F
    iterations: int

    def verify(self):
        try:
            _rank2(self.lattice)
            a,b = self.vector,self.complement
            if (type(a) is not tuple or type(b) is not tuple or
                len(a)!=2 or len(b)!=2 or any(type(x) is not int for x in a+b) or
                abs(a[0]*b[1]-a[1]*b[0])!=1):
                return False
            A,B = _norm(self.lattice,a),_norm(self.lattice,b)
            return (type(self.squared_length) in (int,F) and type(self.iterations) is int
                    and self.iterations>0 and self.squared_length==A
                    and 0<A<=B and 2*abs(_inner(self.lattice,a,b))<=A)
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def gauss_shortest(L,*,max_iterations=10_000):
    """Classical rank-two Gauss reduction and independently checked basis."""
    _rank2(L)
    if type(max_iterations) is not int or max_iterations<1:
        raise ValueError("Expected positive iteration budget")
    a,b = (1,0),(0,1)
    for i in range(1,max_iterations+1):
        A,B = _norm(L,a),_norm(L,b)
        if B<A:
            a,b,A,B = b,a,B,A
        t = round(_inner(L,a,b)/A)
        b = tuple(y-t*x for x,y in zip(a,b))
        if _norm(L,b)>=A:
            result = GaussResult(L,a,b,A,i)
            if not result.verify():
                raise ArithmeticError("Gauss reduced basis failed verification")
            return result
    raise ValueError("Gauss iteration budget exceeded")


def _symbolic(L,*,lightweight=False):
    _,_,C = from_operator(lambda a,b:None)
    term = (C("+a")*C("a")+C("+b")*C("b")
            +C("+a","+b")*C("sum")+C("+a","-b")*C("difference"))
    fn = lightweight_shortest_vector if lightweight else symbolic_shortest_vector
    return fn(L,("a","b"),term)


def benchmark_cases():
    """Fixed tiny geometric examples; no random or cryptographic instances."""
    return tuple(Lattice(name,G) for name,G in (
        ("diagonal",((1,0),(0,16))),
        ("hexagonal",((2,1),(1,2))),
        ("oblique",((5,6),(6,8))),
        ("shared-10",((11,10),(10,11))),
        ("shared-100",((101,100),(100,101))),
        ("shared-1000",((1001,1000),(1000,1001))),
        ("missing-proposal",((5,13),(13,34))),
    ))


def _peak(call):
    if tracemalloc.is_tracing():
        raise ValueError("Benchmark requires exclusive tracemalloc session")
    gc.collect()
    tracemalloc.start()
    try:
        call()
        return tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()


def _count_calls(call):
    """Separate instrumented pass: count actual distance_squared invocations.

    Count calls through every current participating module's imported alias;
    this is not a count of all arithmetic, matrix operations or allocations.
    """
    counter = 0
    original = distance_squared
    def counted(*args,**kwargs):
        nonlocal counter
        counter += 1
        return original(*args,**kwargs)
    modules = (".svp_benchmark",".euclidean_minima",".length_synthesis",
               ".filtration_length_bounds",".symbolic_shortest_vector",".lightweight_svp")
    with ExitStack() as stack:
        for name in modules:
            if name==".svp_benchmark":
                # python -m executes this module under __main__ instead.
                stack.enter_context(patch.dict(globals(),{"distance_squared":counted}))
            else:
                module = importlib.import_module(name,__package__)
                stack.enter_context(patch.object(module,"distance_squared",counted))
        call()
    return counter


def _elapsed(call):
    t = perf_counter_ns()
    result = call()
    return result,perf_counter_ns()-t


@dataclass(frozen=True)
class BenchmarkRow:
    case: str
    method: str
    lower: str
    upper: str
    exact: bool
    construct_ns: int
    verify_ns: int
    construct_peak_bytes: int
    verify_peak_bytes: int
    construct_norm_calls: int
    verify_norm_calls: int
    box_points: int | None
    explicit_proposals: int | None
    gauss_iterations: int | None


def _measure(L,method,build,repeat):
    # Warm up outside the measured repetitions and verify the outcome.
    result = build()
    if not result.verify():
        raise ArithmeticError("Invalid benchmark result")
    a,b = [],[]
    for _ in range(repeat):
        result,t = _elapsed(build)
        a.append(t)
        valid,t = _elapsed(result.verify)
        b.append(t)
        if not valid:
            raise ArithmeticError("Benchmark verification failed")
    if method in ("symbolic","lightweight"):
        lo,hi = result.check()
    else:
        lo = hi = result.squared_length
    return BenchmarkRow(L.name,method,str(lo),str(hi),lo==hi,
                        int(median(a)),int(median(b)),_peak(build),_peak(result.verify),
                        _count_calls(build),_count_calls(result.verify),
                        result.candidates if isinstance(result,EnumerationResult) else None,
                        len(result.candidates) if method in ("symbolic","lightweight") else None,
                        result.iterations if isinstance(result,GaussResult) else None)


def run_benchmark(*,repeat=3,cases=None):
    """Measure separate uninstrumented wall-clock, traced peak and call counts.

    All timed methods start from the same existing Lattice object.
    Symbolic timing includes constructing the category proposal equation.
    Constructors already perform some checks; verification is additional replay.
    """
    if type(repeat) is not int or not 1<=repeat<=21:
        raise ValueError("Expected repeat in 1 through 21")
    cases = benchmark_cases() if cases is None else tuple(cases)
    if not cases or len(cases)>7:
        raise ValueError("Expected one through seven cases")
    rows = []
    for L in cases:
        _rank2(L)
        methods = (("enum-units",lambda:enumerate_shortest(L)),
                   ("enum-pairs",lambda:enumerate_shortest(L,pair_seed=True)),
                   ("gauss",lambda:gauss_shortest(L)),
                   ("symbolic",lambda:_symbolic(L)),
                   ("lightweight",lambda:_symbolic(L,lightweight=True)))
        group = [_measure(L,name,build,repeat) for name,build in methods]
        expected = F(group[0].lower)
        for row in group:
            if not F(row.lower)<=expected<=F(row.upper):
                raise ArithmeticError("Benchmark interval contradicts exact enumeration")
            if row.method not in ("symbolic","lightweight") and not row.exact:
                raise ArithmeticError("Exact baseline was not exact")
        rows.extend(group)
    return tuple(rows)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat",type=int,default=3)
    parser.add_argument("--json",action="store_true")
    args = parser.parse_args(argv)
    rows = run_benchmark(repeat=args.repeat)
    environment = {"python":platform.python_version(),"platform":platform.platform(),
                   "machine":platform.machine(),"processor":platform.processor(),"repeat":args.repeat}
    if args.json:
        print(json.dumps({"environment":environment,"rows":[asdict(row) for row in rows]},sort_keys=True))
    else:
        print("Environment:",environment)
        print("case method squared_interval build_ms verify_ms build_peak_B verify_peak_B build_norm_calls verify_norm_calls box proposals gauss_steps")
        for r in rows:
            print(r.case,r.method,f"[{r.lower},{r.upper}]",
                  f"{r.construct_ns/1e6:.3f}",f"{r.verify_ns/1e6:.3f}",
                  r.construct_peak_bytes,r.verify_peak_bytes,r.construct_norm_calls,
                  r.verify_norm_calls,r.box_points,r.explicit_proposals,r.gauss_iterations)


if __name__=="__main__":
    main()
