"""CCXXIII. One positive even count on an interval, using exact differences."""
from fractions import Fraction
from math import isqrt


def _crossing(scale, decreasing, residue):
    """First odd index from scale where the function drops to the next target."""
    low = scale | 1
    high = ((3*scale+1)//2) | 1
    # The drop exceeds two, so this target is reached by high.
    target = 2*((decreasing(low)-residue)//2) + residue
    while low < high:
        mid = low + 2*((high-low)//4)
        if decreasing(mid) <= target:
            high = mid
        else:
            low = mid+2
    return low


def _ceil_cube(x):
    low, high = 0, 1 << ((x.bit_length()+2)//3)
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 < x:
            low = mid
        else:
            high = mid
    return high


def diameter_row(x, diameter):
    """Choose an odd j >= 5 with one positive even floor on [x, x+diameter].

    Supply integers x >= 1024 and 0 <= diameter <= 5*isqrt(x).
    The diameter may be an upper bound. See doc/large-fibers.md for
    the O(diameter + x^(1/4)) bound. This need not be the least such j.
    """
    if (type(x) is not int or x < 1024 or type(diameter) is not int
            or not 0 <= diameter <= 5*isqrt(x)):
        raise ValueError("Require x >= 1024 and 0 <= diameter <= 5*isqrt(x)")

    scale = max(4*diameter+1, 20*(isqrt(isqrt(x-1))+1))
    if scale**3 <= x:
        # The second differences cross 1/16 modulo two from above.
        start = _crossing(scale, lambda j: Fraction(8*x, j*(j+2)*(j+4)),
                          Fraction(1, 16))
        steps = 68
    else:
        scale = max(2*diameter+2, 8*_ceil_cube(x))
        if 4*scale**2 > x:
            limit = max(scale, isqrt(4*x-1)+1)
            h = x//(2*limit)
            row = x//(2*h)
            return row - (row+1)%2
        # The negative of the first difference crosses -1/4 from above.
        start = _crossing(scale, lambda j: Fraction(2*x, j*(j+2)),
                          Fraction(-1, 4))
        steps = 8

    for j in range(start, start+2*steps+1, 2):
        if x//j % 2 == 0 and x//j == (x+diameter)//j:
            return j
    raise AssertionError("Missing even count after the crossing")
