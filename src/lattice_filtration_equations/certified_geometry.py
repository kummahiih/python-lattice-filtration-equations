"""XCVIII: proof-carrying transport through the typed symbolic map algebra.

No ordinary category operator is redefined. Equality of typed matrices is
the congruence used here, not equality of graphs or of metric summaries.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice
from math import comb
from .transformations import Lattice,LatticeMap,identity_matrix,matmul,transpose
from .exterior_geometry import exterior_map
from .geometric_certificates import IntegralFormWitness,certify_polygon
from .level_geometry import LevelStructure
from .symbolic_maps import MapExpr,prove_equal
from .transformation_egraph import MapSolution,solve_maps


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational values")
    return native_fraction(value)


def _square(rows,n):
    a = tuple(tuple(islice(row,n+1)) for row in islice(rows,n+1))
    if len(a) != n or any(len(row) != n for row in a):
        raise ValueError("Wrong square matrix shape")
    return tuple(tuple(map(_exact,row)) for row in a)


def _integers(a):
    if any(F(x).denominator != 1 for row in a for x in row):
        raise ArithmeticError("Expected integral coordinate transformation")
    return tuple(tuple(int(x) for x in row) for row in a)


def _isometry(mapping):
    if not isinstance(mapping,LatticeMap) or not mapping.is_isometric_isomorphism:
        raise ValueError("Expected a supplied integral isometric isomorphism")


def _kron(a,b):
    return tuple(tuple(x*y for x in ar for y in br) for ar in a for br in b)


def _tensor_matrix(a,m,max_entries):
    _budget(max_entries)
    n = len(a)
    if type(m) is not int or not 1 <= m <= 64 or n**(2*m) > max_entries:
        raise ValueError("Tensor transformation exceeds entry or exponent budget")
    result = ((F(1),),)
    for _ in range(m):
        result = _kron(result,a)
    return result


@dataclass(frozen=True)
class GeometryWitness:
    """Immutable raw polygon witness with optional finite level structure.

    Construction snapshots exact inputs; check() independently establishes
    validity. The object itself is not a trusted proof token.
    """
    lattice: Lattice
    adapted_rows: tuple
    ranks: tuple
    forms: tuple
    slack_factor: F = F(1)
    level: LevelStructure | None = None

    def __post_init__(self):
        if not isinstance(self.lattice,Lattice) or not 2 <= self.lattice.rank <= 64:
            raise ValueError("Expected a lattice of rank from 2 to 64")
        n = self.lattice.rank
        object.__setattr__(self,"adapted_rows",_square(self.adapted_rows,n))
        ranks = tuple(islice(self.ranks,n+2))
        if len(ranks) > n+1 or any(type(k) is not int for k in ranks):
            raise ValueError("Invalid flag ranks")
        object.__setattr__(self,"ranks",ranks)
        object.__setattr__(self,"slack_factor",_exact(self.slack_factor))
        forms = tuple(islice(self.forms,n))
        if len(forms) > n-1:
            raise ValueError("Too many grade witnesses")
        frozen = []
        for w in forms:
            if not isinstance(w,IntegralFormWitness):
                raise TypeError("Expected integral-form witnesses")
            k,m = w.grade,w.exponent
            if type(k) is not int or not 1 <= k < n or type(m) is not int or not 1 <= m <= 64:
                raise ValueError("Invalid interior grade or exponent")
            d = comb(n,k)**m
            # Snapshot bound, independent of the smaller runtime check budget.
            if d*d > 65536:
                raise ValueError("Witness snapshot exceeds 65536 entries")
            frozen.append(IntegralFormWitness(k,m,_exact(w.bound),_square(w.form,d)))
        object.__setattr__(self,"forms",tuple(sorted(frozen,key=lambda w:w.grade)))
        if self.level is not None and (not isinstance(self.level,LevelStructure)
                                       or self.level.lattice != self.lattice):
            raise ValueError("Level structure belongs to a different lattice")

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        return certify_polygon(self.lattice,self.adapted_rows,self.ranks,self.forms,
                               slack_factor=self.slack_factor,max_entries=max_entries,
                               max_bits=max_bits)

    @property
    def density_squared(self):
        return 1/self.lattice.det_squared


@dataclass(frozen=True)
class LevelTransport:
    """A quotient isomorphism induced by a supplied lattice isometry."""
    source: LevelStructure
    target: LevelStructure
    mapping: LatticeMap

    def __post_init__(self):
        _isometry(self.mapping)
        if (not isinstance(self.source,LevelStructure) or not isinstance(self.target,LevelStructure)
                or self.mapping.source != self.source.lattice
                or self.mapping.target != self.target.lattice):
            raise ValueError("Level transport endpoints do not match")
        a = self.mapping.matrix
        b = self.mapping.inverse().matrix
        forward = LevelStructure(self.target.lattice,_integers(matmul(a,self.source.kernel)))
        backward = LevelStructure(self.source.lattice,_integers(matmul(b,self.target.kernel)))
        if forward != self.target or backward != self.source or self.source.order != self.target.order:
            raise ValueError("Map does not identify the two level kernels")

    def forward(self,coordinates):
        x = self.source.label(coordinates)
        y = matmul(self.mapping.matrix,tuple((v,) for v in x))
        return self.target.label(tuple(row[0] for row in _integers(y)))

    def backward(self,coordinates):
        y = self.target.label(coordinates)
        x = matmul(self.mapping.inverse().matrix,tuple((v,) for v in y))
        return self.source.label(tuple(row[0] for row in _integers(x)))


def transport_geometry(source,mapping,*,max_entries=4096,max_bits=1_000_000):
    """Transport raw witnesses, then recheck the target polygon independently."""
    if not isinstance(source,GeometryWitness):
        raise TypeError("Expected a GeometryWitness")
    _isometry(mapping)
    if mapping.source != source.lattice:
        raise ValueError("Source lattice and map do not match")
    before = source.check(max_entries=max_entries,max_bits=max_bits)
    B = matmul(source.adapted_rows,transpose(mapping.matrix))
    forms = []
    inv = mapping.inverse()
    for w in source.forms:
        E = exterior_map(inv,w.grade,max_entries=max_entries)
        T = _tensor_matrix(E.matrix,w.exponent,max_entries)
        phi = matmul(transpose(T),matmul(w.form,T))
        forms.append(IntegralFormWitness(w.grade,w.exponent,w.bound,phi))
    level = None
    if source.level is not None:
        level = LevelStructure(mapping.target,_integers(matmul(mapping.matrix,source.level.kernel)))
        LevelTransport(source.level,level,mapping)
    target = GeometryWitness(mapping.target,B,source.ranks,tuple(forms),source.slack_factor,level)
    after = target.check(max_entries=max_entries,max_bits=max_bits)
    if before != after or source.density_squared != target.density_squared:
        raise ArithmeticError("Isometry changed the verified polygon or density")
    return target


@dataclass(frozen=True)
class CertifiedRewrite:
    """Checked typed rewrite and replayable source/target geometry evidence."""
    source: GeometryWitness
    target: GeometryWitness
    solution: MapSolution

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        """Recheck exact map equality and transport; invalid evidence returns False."""
        try:
            if (type(self.source) is not GeometryWitness or type(self.target) is not GeometryWitness
                    or type(self.solution) is not MapSolution or not self.solution.verify()):
                return False
            if not prove_equal(self.solution.original,self.solution.expression):
                return False
            return self.target == transport_geometry(
                self.source,self.solution.expression.value,max_entries=max_entries,max_bits=max_bits)
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False

    def level_transport(self,*,max_entries=4096,max_bits=1_000_000):
        if not self.verify(max_entries=max_entries,max_bits=max_bits):
            raise ValueError("Invalid certified geometry rewrite")
        if self.source.level is None or self.target.level is None:
            raise ValueError("No level structure supplied")
        return LevelTransport(self.source.level,self.target.level,self.solution.expression.value)


def simplify_certified_isometry(source,expression,*,objective="compact",max_rounds=4,
                                  max_nodes=500,max_entries=4096,max_bits=1_000_000):
    """Simplify the typed map and retain an independently checked geometry witness.

    Only the final composite must be an isometric isomorphism; intermediate
    maps are not silently assumed isometric. No global optimum is claimed.
    """
    if not isinstance(expression,MapExpr):
        raise TypeError("Expected a typed MapExpr")
    target = transport_geometry(source,expression.value,max_entries=max_entries,max_bits=max_bits)
    solution = solve_maps(expression,objective=objective,max_rounds=max_rounds,max_nodes=max_nodes)
    result = CertifiedRewrite(source,target,solution)
    if not result.verify(max_entries=max_entries,max_bits=max_bits):
        raise ArithmeticError("Extracted expression failed certificate replay")
    return result


def worked_example():
    from .symbolic_maps import atom
    from .transformations import change_basis
    L = Lattice("diagonal",((1,0),(0,4)))
    I = ((1,0),(0,1))
    source = GeometryWitness(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),),
                             level=LevelStructure(L,((2,1),(0,2))))
    b = atom("b",change_basis(L,((1,1),(0,1)),"oblique"))
    f = b.inverse()
    expression = f.then(b).then(f)
    return simplify_certified_isometry(source,expression)


def main():
    c = worked_example()
    print("typed expression:",c.solution.original,"->",c.solution.expression)
    print("cost:",c.solution.original_cost,"->",c.solution.cost)
    print("polygon:",c.target.check().determinants)
    print("level order:",c.target.level.order,"verified:",c.verify())
    assert c.verify()


if __name__ == "__main__":
    main()
