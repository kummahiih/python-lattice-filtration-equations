"""Deterministic work accounting in the automatic inverter. These are counts,
not timings. Does not include other divisions, e.g. block-index arithmetic.
"""
from pathlib import Path
from math import isqrt
from fractions import Fraction
import sys
# Load the standard-library module directly for isolated pre-install replay.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src" / "lattice_filtration_equations"))
import tied_roots as t


def measure(n,b):
    original=t.edges
    calls=[]
    def record(x):
        calls.append(x)
        return original(x)
    w,v=t.params(n,Fraction(1,b))
    p=t._bracket(w,v)
    ranges=t._windows(n,w,v,p)
    segmented=(n-1)*v<=p*w
    visits=0
    if segmented:
        for lo,hi in ranges:
            for d in range(1,isqrt(hi)+1):
                visits+=max(0,hi//d-max(d,-(-lo//d))+1)
    t.edges=record
    try:
        xs=t.recover(n,Fraction(1,b))
    finally:
        t.edges=original
    print(n,b,p,'segment' if segmented else 'blocks',len(xs),
          isqrt(xs[-1]) if xs else '-',len(calls),sum(map(isqrt,calls)),visits)


if __name__=="__main__":
    print('n b p mode hits check-last-divs list-E-calls list-E-divs segment-visits')
    for n,b in [(3,23),(5,46),(5,72),(237,7342),(3,120),(5,174),(74047,4115036)]:
        measure(n,b)
