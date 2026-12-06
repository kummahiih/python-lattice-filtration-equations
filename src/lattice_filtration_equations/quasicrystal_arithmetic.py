"""CXXII: prime congruence filtrations of an octagonal quasicrystal parent."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cmp_to_key
from math import floor, prod, sqrt
from pathlib import Path

from sympy import Matrix

from .arithmetic_deformation import _kernel
from .arithmetic_filtration import CompatibilityStep
from .degree_laws import index_identity
from .filtration import canonical_filtration
from .geometry import Site, geometric_from_operator
from .level_geometry import LevelStructure
from .quasicrystal import quasicrystal, _oct_coords
from .rational_product_formula import product_formula
from .transformations import Lattice, LatticeMap, identity_matrix


def _native(matrix):
    if any(x.q != 1 for x in matrix):
        raise ValueError("Expected an integral matrix")
    return tuple(tuple(int(x) for x in row) for row in matrix.tolist())


def _constraint(prime, row):
    ledger = product_formula(prime)
    if type(prime) is not int or ledger.valuations != ((prime, 1),):
        raise ValueError("Expected a bounded positive prime")
    row = tuple(row)
    if len(row) != 4 or any(type(x) is not int for x in row):
        raise ValueError("Expected four native integer row coefficients")
    return prime, tuple(x % prime for x in row)


def _rotation_powers(level):
    h = Matrix(level.kernel)
    r = quasicrystal("octagonal").rotation_matrix()
    return tuple(j for j in range(8)
                 if all(x.q == 1 for x in h.inv()*r**j*h))


def _canonical_profile(level, lattice, powers):
    """Exact slope profiles for certified symmetry or orthogonal small blocks.

    Return None, not a heuristic, when neither argument applies.
    """
    g = lattice.gram
    if 1 in powers:
        h = Matrix(level.kernel)
        r = h.inv()*quasicrystal("octagonal").rotation_matrix()*h
        if (abs(r.det()) != 1 or not r.charpoly().as_poly().is_irreducible
                or r.T*Matrix(g)*r != Matrix(g)):
            raise ArithmeticError("Irreducible rotation certificate failed")
        return ((4, lattice.det_squared),)
    # Connected components of nonzero Gram entries give orthogonal blocks.
    remaining = set(range(4))
    pieces = []
    while remaining:
        block = {min(remaining)}
        while True:
            enlarged = block | {j for j in remaining
                               if any(g[i][j] for i in block)}
            if enlarged == block:
                break
            block = enlarged
        remaining -= block
        if len(block) > 2:
            return None
        b = sorted(block)
        gram = tuple(tuple(int(g[i][j]) for j in b) for i in b)
        pieces.extend((s.quotient_rank, s.quotient_det_squared)
                      for s in canonical_filtration(gram)[1:])
    def compare(a, b):
        x, y = a[1]**b[0], b[1]**a[0]
        return (x > y)-(x < y)
    pieces.sort(key=cmp_to_key(compare))
    grouped = []
    for r,d in pieces:
        if grouped and compare(grouped[-1], (r,d)) == 0:
            s,e = grouped.pop()
            grouped.append((r+s,d*e))
        else:
            grouped.append((r,d))
    if sum(r for r,_ in grouped) != 4 or prod(d for _,d in grouped) != lattice.det_squared:
        raise ArithmeticError("Orthogonal slope profile failed")
    return tuple(grouped)


@dataclass(frozen=True)
class ParentStage:
    level: LevelStructure
    lattice: Lattice
    ledger: object
    rotation_powers: tuple
    slope_profile: tuple | None

    @property
    def index(self):
        return self.level.order

    @property
    def density_ratio(self):
        """Infinite model-set density relative to the unchanged window/parent."""
        return F(1, self.index)

    @property
    def canonical_ranks(self):
        if self.slope_profile is None:
            return None
        ranks = [0]
        for r,_ in self.slope_profile:
            ranks.append(ranks[-1]+r)
        return tuple(ranks)

    def accepts(self, n):
        q = quasicrystal("octagonal")
        n = q._coefficients(n)
        return self.level.label(n) == (0,0,0,0) and q.accepts(n)

    def indices(self, radius, *, max_candidates=1_000_000):
        """Filter one fixed original coefficient box, not a deformed box."""
        q = quasicrystal("octagonal")
        for n in q.indices(radius, max_candidates=max_candidates):
            if self.level.label(n) == (0,0,0,0):
                yield n

    def as_term(self, radius, *, max_candidates=1_000_000):
        """Geometric term with original parent coordinates as site labels."""
        q = quasicrystal("octagonal")
        _, _, C = geometric_from_operator(2)
        return C(*(Site(",".join(map(str,n)), q.projection(n))
                   for n in self.indices(radius, max_candidates=max_candidates)))


def _data(constraints):
    constraints = tuple(_constraint(p, row) for p,row in constraints)
    ambient = Lattice("Z4", identity_matrix(4))
    stages, steps = [], []
    for i in range(len(constraints)+1):
        level = LevelStructure(ambient, _kernel(4, constraints[:i]))
        lattice = level.kernel_lattice(name=f"K{i}")
        ledger = product_formula(level.order)
        powers = _rotation_powers(level)
        profile = _canonical_profile(level, lattice, powers)
        stage = ParentStage(level, lattice, ledger, powers, profile)
        if stages:
            previous = stages[-1]
            a = _native(Matrix(previous.level.kernel).inv()*Matrix(level.kernel))
            inclusion = LatticeMap(lattice, previous.lattice, a)
            quotient = LevelStructure(previous.lattice, a)
            idx, image, target = index_identity(inclusion)
            if (not inclusion.is_isometric_embedding or quotient.order != idx
                    or previous.index*idx != stage.index
                    or image != lattice.det_squared or image != idx**2*target):
                raise ArithmeticError("Parent inclusion certificate failed")
            steps.append(CompatibilityStep(inclusion, quotient, product_formula(idx)))
        if lattice.det_squared != level.order**2:
            raise ArithmeticError("Parent covolume/index identity failed")
        stages.append(stage)
    if prod(s.index for s in steps) != stages[-1].index:
        raise ArithmeticError("Parent index chain failed")
    if steps:
        composed = steps[-1].inclusion
        for step in reversed(steps[:-1]):
            composed = composed.then(step.inclusion)
        if composed.matrix != stages[-1].level.kernel:
            raise ArithmeticError("Parent inclusion composite failed")
    return constraints, tuple(stages), tuple(steps)


@dataclass(frozen=True)
class ParentCompatibility:
    constraints: tuple
    stages: tuple[ParentStage, ...]
    steps: tuple[CompatibilityStep, ...]

    @property
    def indices(self):
        return tuple(s.index for s in self.stages)

    @property
    def step_indices(self):
        return tuple(s.index for s in self.steps)

    def verify(self):
        try:
            return ((self.constraints, self.stages, self.steps) == _data(self.constraints)
                    and all(s.ledger.verify() for s in (*self.stages, *self.steps)))
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def parent_compatibility(constraints):
    """Ordered prime-linear congruences on the original octagonal Z4 parent."""
    return ParentCompatibility(*_data(constraints))


def worked_example():
    return parent_compatibility(((2,(1,0,1,0)), (2,(0,1,0,1)),
                                 (2,(1,0,0,0)), (2,(0,1,0,0))))


def render_svg():
    c = worked_example()
    radius = 5
    all_indices = tuple(c.stages[0].indices(radius))
    headings = ("Original parent", "Opposite pair even", "Both pairs even",
                "First pair all even", "All coordinates even")
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="862" viewBox="0 0 1080 862">',
        '<title>Arithmetic filtration of an octagonal quasicrystal</title>',
        '<desc>Five nested projected point sets, with a fixed parent coefficient box and internal window. Pale dots indicate removed sites. Rotation symmetry alternates between eightfold and fourfold.</desc>',
        '<rect width="1080" height="862" fill="#f3f5f4"/>',
        '<g font-family="DejaVu Sans, sans-serif" fill="#1c3244">',
        '<text x="24" y="39" font-size="29" font-weight="bold">Arithmetic filtration of a quasicrystal</text>',
        '<text x="24" y="65" font-size="16">Same rank-four parent, physical projection and octagonal window · successive parity constraints</text>',
    ]
    for i, stage in enumerate(c.stages):
        x, y = 18+352*(i%3), 88+376*(i//3)
        chosen = set(stage.indices(radius))
        def pixel(n):
            X,Y = _oct_coords(n)
            u,v = ((a+b*sqrt(2))/2 for a,b in (X,Y))
            return floor(x+170+12*u+0.5), floor(y+184-12*v+0.5)
        def dots(points):
            return " ".join(f"M{a} {b}h0" for a,b in map(pixel, points))
        color = "#087d80" if 1 in stage.rotation_powers else "#b74b36"
        ranks = " → ".join(map(str, stage.canonical_ranks))
        out.extend([
            f'<rect x="{x}" y="{y}" width="340" height="360" rx="12" fill="white" stroke="#d3dcd9"/>',
            f'<text x="{x+14}" y="{y+28}" font-size="19" font-weight="bold">K{i} · {headings[i]}</text>',
            f'<text x="{x+14}" y="{y+50}" font-size="14">Index {stage.index} · density {stage.density_ratio} · {len(stage.rotation_powers)}-fold</text>',
            f'<path d="{dots(n for n in all_indices if n not in chosen)}" stroke="#dce4e4" stroke-width="2.8" stroke-linecap="round" fill="none"/>',
            f'<path d="{dots(n for n in all_indices if n in chosen)}" stroke="{color}" stroke-width="4" stroke-linecap="round" fill="none"/>',
            f'<text x="{x+14}" y="{y+333}" font-size="14">Finite patch: {len(chosen)} sites</text>',
            f'<text x="{x+14}" y="{y+351}" font-size="14">Canonical ranks: {ranks}</text>',
        ])
    out.extend([
        '<rect x="722" y="464" width="340" height="360" rx="12" fill="#eaf0ee"/>',
        '<text x="740" y="501" font-size="20" font-weight="bold">What changes?</text>',
        '<text x="740" y="537" font-size="17">Index: 1 → 2 → 4 → 8 → 16</text>',
        '<text x="740" y="567" font-size="15">Each new constraint halves density.</text>',
        '<text x="740" y="601" font-size="15">Eightfold symmetry returns twice.</text>',
        '<circle cx="747" cy="650" r="5" fill="#087d80"/><text x="761" y="655" font-size="15">Eightfold retained sites</text>',
        '<circle cx="747" cy="680" r="5" fill="#b74b36"/><text x="761" y="685" font-size="15">Fourfold retained sites</text>',
        '<circle cx="747" cy="710" r="5" fill="#dce4e4"/><text x="761" y="715" font-size="15">Excluded original sites</text>',
        '<text x="740" y="758" font-size="14">Finite counts are not density estimates.</text>',
        '<text x="740" y="782" font-size="14">No physical translation period is implied.</text>',
        '</g>', '</svg>',
    ])
    return "\n".join(out)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path)
    args = parser.parse_args()
    c = worked_example()
    if args.svg is not None:
        args.svg.write_text(render_svg(), encoding="utf-8")
    else:
        for s in c.stages:
            print(s.lattice.name, s.index, s.density_ratio, s.rotation_powers,
                  s.canonical_ranks)
        print("verified:", c.verify())


if __name__ == "__main__":
    main()
