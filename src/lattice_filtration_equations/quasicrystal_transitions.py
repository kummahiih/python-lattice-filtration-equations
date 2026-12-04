"""Exact block parent deformations and independent cut-and-project windows.

The metric on the parent and the projection/window data are separate.
No general nonorthogonal high-rank solver or physical energy is assumed.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import product
from math import prod

from .crystal_filtration import GramFiltration, _rational, _units, _vertices
from .dual_examples import RationalStage
from .quasicrystal import CutProject, _oct_coords, _pent_norm, _add, _neg, _abs, _le
from .geometry import geometric_from_operator, l


def paired_parent_filtration(correlations, *, unpaired=0):
    """Orthogonal sum of Gram blocks [[1,t],[t,1]] and unit lines.

    Exact all-rank minima by orthogonal-sum convolution. Sorted semistable
    pieces give an adapted integral flag, merging equal normalized slopes.
    The number of pairs and unit lines is arbitrary; no enumeration.
    """
    ts = tuple(_rational(t) for t in correlations)
    if type(unpaired) is not int or unpaired < 0:
        raise ValueError("unpaired must be a nonnegative integer")
    if any(abs(t) >= 1 for t in ts):
        raise ValueError("each correlation must lie strictly between -1 and 1")
    n = 2*len(ts)+unpaired
    if n == 0:
        raise ValueError("parent rank must be positive")
    units = _units(n)
    g = [list(map(F, row)) for row in units]
    pieces = []  # (basis rows, squared covolume)
    minima = (F(1),)

    def convolve(left, right):
        return tuple(min(left[i]*right[r-i]
                         for i in range(len(left)) if 0 <= r-i < len(right))
                     for r in range(len(left)+len(right)-1))

    for k,t in enumerate(ts):
        i,j = 2*k,2*k+1
        g[i][j] = g[j][i] = t
        u,v = units[i],units[j]
        a = abs(t)
        d = 1-t*t
        m = min(F(1),2*(1-a))
        minima = convolve(minima,(F(1),m,d))
        if a > F(3,5):
            sign = 1 if t > 0 else -1
            w = tuple(x-sign*y for x,y in zip(u,v))
            pieces.extend([((w,),m),((v,),d/m)])
        else:
            pieces.append(((u,v),d))
    for k in range(2*len(ts),n):
        minima = convolve(minima,(F(1),F(1)))
        pieces.append(((units[k],),F(1)))

    def compare(a,b):
        x = a[1]**len(b[0])
        y = b[1]**len(a[0])
        return (x > y)-(x < y)

    pieces.sort(key=cmp_to_key(compare))
    grouped = []
    for basis,d in pieces:
        if grouped and compare(grouped[-1],(basis,d)) == 0:
            previous,pd = grouped.pop()
            grouped.append((previous+basis,pd*d))
        else:
            grouped.append((basis,d))

    stages = [RationalStage((),F(1),None,0)]
    prefix = ()
    volume = F(1)
    for basis,d in grouped:
        prefix += basis
        volume *= d
        if minima[len(prefix)] != volume:
            raise ArithmeticError("stage does not attain the rank minimum")
        stages.append(RationalStage(prefix,volume,d,len(basis)))
    result = GramFiltration(tuple(map(tuple,g)),minima,tuple(stages))
    if result.vertices != _vertices(minima):
        raise ArithmeticError("semistable pieces disagree with polygon")
    return result


def density_ratio(scale, internal_dimension):
    """Relative model-set density under uniform window dilation, fixed CPS."""
    s = _rational(scale)
    if s <= 0 or type(internal_dimension) is not int or internal_dimension < 0:
        raise ValueError("positive scale and nonnegative internal dimension required")
    return s**internal_dimension


@dataclass(frozen=True)
class ScaledWindow:
    """Closed dilated window; rational internal translation for the octagon.

    Uses the existing exact quadratic-field inequalities. The pentagonal
    disk currently permits only zero translation. No parent metric changes.
    """
    model: CutProject
    scale: F = F(1)
    shift: tuple = (0,0)

    def __post_init__(self):
        if not isinstance(self.model,CutProject):
            raise TypeError("expected a CutProject model")
        s = _rational(self.scale)
        shift = tuple(_rational(x) for x in self.shift)
        if s <= 0 or len(shift) != 2:
            raise ValueError("positive scale and a two-dimensional shift required")
        if self.model.kind == "pentagonal" and any(shift):
            raise NotImplementedError("translated disk not implemented")
        object.__setattr__(self,"scale",s)
        object.__setattr__(self,"shift",shift)

    def accepts(self,n):
        n = self.model._coefficients(n)
        s = self.scale
        if self.model.kind == "pentagonal":
            return _le(_pent_norm(n,True),(32*s*s,0),5)
        X,Y = _oct_coords(n,True)
        X = _add(X,(-2*self.shift[0],0))
        Y = _add(Y,(-2*self.shift[1],0))
        return (all(_le(_abs(v,2),(s,s),2) for v in (X,Y)) and
                all(_le(_abs(v,2),(2*s,s),2)
                    for v in (_add(X,Y),_add(X,_neg(Y)))))

    def indices(self,radius,*,max_candidates=1_000_000):
        """Finite symmetric parent box, not a physical-space ball."""
        if type(radius) is not int or radius < 0:
            raise ValueError("radius must be a nonnegative integer")
        if type(max_candidates) is not int or max_candidates < 1:
            raise ValueError("max_candidates must be a positive integer")
        if (2*radius+1)**4 > max_candidates:
            raise ValueError("coefficient box exceeds candidate budget")
        for n in product(range(-radius,radius+1),repeat=4):
            if self.model.kind == "pentagonal":
                last = -sum(n)
                if abs(last) > radius:
                    continue
                n = (*n,last)
            if self.accepts(n):
                yield n

    def as_term(self,radius,*,label=None,max_candidates=1_000_000):
        """Ordinary finite category term, with unchanged connector semantics."""
        _,O,C = geometric_from_operator(2)
        points = tuple(self.model.projection(n) for n in
                       self.indices(radius,max_candidates=max_candidates))
        if not points:
            return O
        term = C(*points)
        return term if label is None else l(term,label)
