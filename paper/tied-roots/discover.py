"""Optional witness search with n variable and q=1/(2T).
Portable Python reproduction of the interval search, restricted to the range
needed for the ten-member example. Evidence of existence only. For complete
certification use experiments.py, which is independent of this discovery.
"""
from array import array
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from experiments import direct
from tied_roots import recover
from fractions import Fraction

def explore(lower, upper, limit=2519363, scales=60, target=10):
    counts=direct(limit)
    # Strict increase makes this a single-valued partial inverse.
    inv=array('I',[0])*(counts[-1]+1)
    for x in range(6,limit+1):
        inv[counts[x]]=x
    for v in range(lower,upper+1):
        intervals=[]
        for k in range(1,min(scales,counts[-1]//v)+1):
            x=inv[k*v]
            if x:
                left=max(3,x//(2*k+1)+1)
                right=x//(2*k)
                right-=(right+1)%2
                if left<=right:
                    intervals.append((left,right,x))
        if len(intervals)>=target:
            for n in sorted({b for a,b,x in intervals}):
                xs=[x for a,b,x in intervals if a<=n<=b]
                if len(xs)>=target:
                    yield n,2*v,xs

if __name__=="__main__":
    for n,b,xs in explore(2000000,2100000):
        print(n,b,xs,'complete',recover(n,Fraction(1,b)))
