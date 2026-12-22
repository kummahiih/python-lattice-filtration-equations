"""XCVI: classical dominance, partition equations and exact polygon evaluation.

The order follows Paper 1: x is dominated by y when all ordered prefix
sums of x are at most those of y and their totals agree. No implicit
sorting, representation-theory construction, or canonical flag search.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import accumulate, combinations_with_replacement, islice
from math import comb, prod


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _rank(n):
    if type(n) is not int or not 1 <= n <= 4096:
        raise ValueError("Expected dimension from 1 to 4096")


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational values")
    return native_fraction(value)


def _profile(values, n=None):
    if n is None:
        v = tuple(islice(values,4097))
        _rank(len(v))
    else:
        v = tuple(islice(values,n+1))
        if len(v) != n:
            raise ValueError("Profile dimensions differ")
    return tuple(map(_exact,v))


def prefix_sums(values):
    return tuple(accumulate(_profile(values),initial=F(0)))


def dominance_gaps(lower, upper):
    """Signed prefix gaps, including zero and the total difference."""
    x = _profile(lower)
    y = _profile(upper,len(x))
    return tuple(accumulate((b-a for a,b in zip(x,y)),initial=F(0)))


def dominated_by(lower, upper):
    gaps = dominance_gaps(lower,upper)
    return gaps[-1] == 0 and all(g >= 0 for g in gaps)


def _polygon(values,n):
    u = _profile(values,n+1)
    if u[0]:
        raise ValueError("Polygon must start at zero")
    return u


def evaluate_profile(profile, polygon):
    """Definition 16.1(c), equivalently dot product with polygon increments."""
    x = _profile(profile)
    u = _polygon(polygon,len(x))
    return sum((a*(b-c) for a,b,c in zip(x,u[1:],u)),F(0))


@dataclass(frozen=True)
class DominanceCertificate:
    gaps: tuple
    curvatures: tuple
    difference: F

    @property
    def dominated(self):
        return self.gaps[-1] == 0 and all(g >= 0 for g in self.gaps)

    @property
    def concave(self):
        return all(c >= 0 for c in self.curvatures)

    @property
    def monotone(self):
        """Both sufficient premises hold; false does not imply a reversed inequality."""
        return self.dominated and self.concave and self.difference >= 0


def dominance_certificate(lower,upper,polygon):
    """Exact Abel ledger, including the endpoint term for unequal totals."""
    x = _profile(lower)
    y = _profile(upper,len(x))
    u = _polygon(polygon,len(x))
    gaps = dominance_gaps(x,y)
    curvatures = tuple(2*u[i]-u[i-1]-u[i+1] for i in range(1,len(x)))
    difference = evaluate_profile(y,u)-evaluate_profile(x,u)
    expected = sum((g*c for g,c in zip(gaps[1:-1],curvatures)),F(0))
    expected += gaps[-1]*(u[-1]-u[-2])
    if expected != difference:
        raise ArithmeticError("Abel identity failed")
    return DominanceCertificate(gaps,curvatures,difference)


@dataclass(frozen=True)
class Partition:
    """Fixed-dimensional nonincreasing nonnegative integer row profile."""
    rows: tuple

    def __post_init__(self):
        rows = tuple(islice(self.rows,4097))
        _rank(len(rows))
        if any(type(x) is not int or x < 0 for x in rows) or any(
                a < b for a,b in zip(rows,rows[1:])):
            raise ValueError("Expected nonincreasing nonnegative integer rows")
        object.__setattr__(self,"rows",rows)

    @property
    def rank(self):
        return len(self.rows)

    @property
    def size(self):
        return sum(self.rows)

    @property
    def width(self):
        return self.rows[0]

    @property
    def multiplicities(self):
        """Number of columns of each height 1,...,n; no diagram expansion."""
        return tuple(a-b for a,b in zip(self.rows,self.rows[1:]+(0,)))

    @classmethod
    def from_multiplicities(cls,values):
        a = tuple(islice(values,4097))
        _rank(len(a))
        if any(type(x) is not int or x < 0 for x in a):
            raise ValueError("Expected nonnegative integer multiplicities")
        return cls(tuple(reversed(tuple(accumulate(reversed(a))))))

    @classmethod
    def rectangle(cls,n,g,m):
        _rank(n)
        if type(g) is not int or not 0 <= g <= n or type(m) is not int or m < 0:
            raise ValueError("Invalid rectangle height or width")
        return cls((m,)*g+(0,)*(n-g))

    @property
    def reduced(self):
        return Partition(tuple(x-self.rows[-1] for x in self.rows))

    @property
    def is_reduced(self):
        return self.rows[-1] == 0

    @property
    def f(self):
        n = self.rank
        return sum(a*g*(n-g) for g,a in enumerate(self.multiplicities,1))

    @property
    def tau(self):
        return self.rank**2//4

    def __add__(self,other):
        if not isinstance(other,Partition) or self.rank != other.rank:
            raise ValueError("Partition dimensions differ")
        return Partition(tuple(a+b for a,b in zip(self.rows,other.rows)))

    def scale(self,k):
        if type(k) is not int or k < 0:
            raise ValueError("Expected nonnegative integer scale")
        return Partition(tuple(k*a for a in self.rows))

    def dominated_by(self,other):
        if not isinstance(other,Partition):
            raise TypeError("Expected a Partition")
        return dominated_by(self.rows,other.rows)

    def evaluate(self,polygon):
        return evaluate_profile(self.rows,polygon)

    def determinant_product(self,determinants,*,max_bits=1_000_000):
        """Product of squared stage covolumes with column multiplicities.

        For a degree polygon u_g=-log(V_g)/2, this is exp(-2*u(shape)).
        The supplied V_g need not come from a canonical filtration.
        """
        _budget(max_bits)
        v = _profile(determinants,self.rank+1)
        if v[0] != 1 or any(x <= 0 for x in v):
            raise ValueError("Expected positive squared determinants starting at one")
        factors = tuple((d,a) for d,a in zip(v[1:],self.multiplicities) if d != 1 and a)
        if 1+sum(a*max(d.numerator.bit_length(),d.denominator.bit_length())
                 for d,a in factors) > max_bits:
            raise ValueError("Determinant product exceeds bit budget")
        return prod((d**a for d,a in factors),start=F(1))


def degree_polygon_concave(determinants):
    """Log-free check of concavity of -log(V_g)/2 at all adjacent ranks."""
    v = tuple(islice(determinants,4098))
    if not 2 <= len(v) <= 4097:
        raise ValueError("Expected determinants for ranks zero through n")
    v = tuple(map(_exact,v))
    if v[0] != 1 or any(x <= 0 for x in v):
        raise ValueError("Expected positive squared determinants starting at one")
    return all(b*b <= a*c for a,b,c in zip(v,v[1:],v[2:]))


def reduced_gap(nu,mu):
    """Lemma 16.2(b) exact loss with its reduced-width premise checked."""
    if not isinstance(nu,Partition) or not isinstance(mu,Partition):
        raise TypeError("Expected partitions")
    if nu.rank < 2 or not nu.is_reduced or not mu.dominated_by(nu.scale(2)):
        raise ValueError("Expected reduced nu and mu dominated by twice nu")
    loss = 2*nu.f-mu.f
    if mu.reduced.width > nu.width:
        raise ValueError("Reduced width premise does not hold")
    bound = F(nu.f,nu.tau)
    if loss < bound:
        raise ArithmeticError("Reduced-width loss bound failed")
    return loss,bound


def paired_shape(alpha,g,m):
    """Definition 16.3: replace pairs of height-g columns by g-c,g+c.

    The compressed multiplicity construction is checked against the
    independently specified row formula. Height zero contributes nothing.
    """
    if not isinstance(alpha,Partition):
        raise TypeError("Expected a Partition")
    n = alpha.rank
    if type(g) is not int or not 0 < g < n or type(m) is not int or m < 0:
        raise ValueError("Expected an interior grade and nonnegative width")
    if alpha.width > m or any(alpha.rows[min(g,n-g):]):
        raise ValueError("Partition is outside the specified rectangle")
    a = [0]*n
    a[g-1] = 2*(m-alpha.width)
    for c,count in enumerate(alpha.multiplicities,1):
        if not count:
            continue
        if g-c:
            a[g-c-1] += count
        a[g+c-1] += count
    result = Partition.from_multiplicities(a)
    expected = tuple(2*m-x for x in reversed(alpha.rows[:g]))+alpha.rows[:n-g]
    if result.rows != expected:
        raise ArithmeticError("Column equation and row formula disagree")
    return result


def paired_loss(alpha,g,m):
    """Exact f-loss from the rectangular shape, with no column expansion."""
    nu = paired_shape(alpha,g,m)
    loss = 2*sum(a*c*c for c,a in enumerate(alpha.multiplicities,1))
    if nu.f != 2*m*g*(alpha.rank-g)-loss:
        raise ArithmeticError("Paired column loss identity failed")
    return loss


def rectangle_partitions(n,g,m,*,even_nonzero=False,max_shapes=100_000):
    """Bounded enumeration of A_m or its even nonempty subset.

    For P_j supply m=2*j. Budget charges the entire rectangle family,
    not just its selected parity subset.
    """
    _rank(n)
    _budget(max_shapes)
    if type(g) is not int or not 0 < g < n or type(m) is not int or m < 0:
        raise ValueError("Expected an interior grade and nonnegative width")
    if type(even_nonzero) is not bool:
        raise ValueError("Expected a Boolean parity flag")
    h = min(g,n-g)
    if comb(m+h,h) > max_shapes:
        raise ValueError("Rectangle partition family exceeds budget")
    for inc in combinations_with_replacement(range(m+1),h):
        a = Partition(tuple(reversed(inc))+(0,)*(n-h))
        if not even_nonzero or (a.size and a.size % 2 == 0):
            yield a


def incidence_equation(shape,*,max_pairs=4096):
    """Frozen rectangle minus absent slots equals explicit occupied slots.

    Distinct column labels retain multiplicities; return row counts after
    contextual equality and independent arithmetic comparison.
    """
    from category_equations import from_operator
    from .semantics import context_equal
    if not isinstance(shape,Partition):
        raise TypeError("Expected a Partition")
    _budget(max_pairs)
    if shape.rank*shape.width > max_pairs:
        raise ValueError("Diagram exceeds incidence budget")
    if not shape.width:
        return shape.rows
    _,O,C = from_operator(lambda a,b: None)
    rows = tuple(f"r:{i}" for i in range(shape.rank))
    cols = tuple(f"c:{j}" for j in range(shape.width))
    def rect(src,dst):
        return O*(C(*src)*C(*dst))*O
    full = rect(rows,cols)
    absent,present = C(),C()
    for i,r in enumerate(rows):
        if shape.rows[i]:
            present += rect((r,),cols[:shape.rows[i]])
        if shape.rows[i] < shape.width:
            absent += rect((r,),cols[shape.rows[i]:])
    residual = full-absent
    if not context_equal(residual,present):
        raise ArithmeticError("Diagram residual changed its interface")
    counts = tuple(sum(e.source == r for e in residual.operations) for r in rows)
    if counts != shape.rows:
        raise ArithmeticError("Diagram row counts changed")
    return counts


def main():
    a = Partition((2,1,0,0))
    b = paired_shape(a,2,3)
    print("paired rows:",b.rows,"column multiplicities:",b.multiplicities,
          "loss:",paired_loss(a,2,3))
    assert incidence_equation(b) == b.rows


if __name__ == "__main__":
    main()
