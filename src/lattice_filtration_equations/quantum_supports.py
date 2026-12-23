"""CCIX. All supports for the minimum register at A=7,8,9 and B>=1.

A support is the union of two sets of site numbers. Residues identify
the word. Feasibility means that some amplitudes on exactly this union
satisfy the recovery test. No numerical threshold is used.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import comb, prod

from .categorical_foundations import Frame
from .discard_roots import MaskProgram, _edge_term


def _selections(slots, radius):
    # At most two U sites fit in an arc. Every pair is tested explicitly.
    return tuple((x,) for x in slots) + tuple(
        (x, y) for x, y in combinations(slots, 2) if y - x > 2*radius
    )


def _indices(row, allowed):
    row = frozenset(row)
    if any(type(x) is not int or x not in allowed for x in row):
        raise ValueError("Site outside the prescribed residue classes")
    return row


@dataclass(frozen=True)
class MinimumSupports:
    """The two least-prime-factor classes on 3B+2 periods of length 30."""
    a: int
    b: int

    def __post_init__(self):
        if type(self.a) is not int or self.a not in (7, 8, 9):
            raise ValueError("Position radius must be 7, 8 or 9")
        if type(self.b) is not int or self.b < 1:
            raise ValueError("Expected a positive integer phase radius")

    @property
    def periods(self):
        return 3*self.b + 2

    @property
    def levels(self):
        return 30*self.periods

    @property
    def u_sites(self):
        return tuple(range(3, self.levels, 6))

    @property
    def v_sites(self):
        return tuple(30*j + r for j in range(self.periods) for r in (5, 25))

    def _counts(self):
        # Singleton and double choices for the 50 and 60 gaps, respectively.
        return {7: (4, 1, 5, 3), 8: (2, 0, 4, 1), 9: (2, 0, 4, 0)}[self.a]

    def size_polynomial(self, z):
        """At z=1 count supports. At z=0 count minimal supports.

        For general z, each support contributes z raised to its number
        of extra sites. At -1 this counts probability-space components.
        """
        r, p, h, t = self._counts()
        return self.periods * (r + p*z)**self.b * (2*h + (2*t+1)*z)

    def face_counts(self):
        """Coefficient k counts k-dimensional probability cells."""
        r, p, h, t = self._counts()
        coeff = [comb(self.b, k) * r**(self.b-k) * p**k for k in range(self.b+1)]
        return tuple(self.periods * (2*h*x + (2*t+1)*y)
                     for x, y in zip(coeff + [0], [0] + coeff))

    def v_patterns(self):
        """Read cyclic windows in the order obtained by stepping three V slots."""
        v = self.v_sites
        w = 2*self.b + 1
        for i in range(len(v)):
            row = frozenset(v[(i + 3*j) % len(v)] for j in range(w))
            yield row
            if i % 2:
                yield row | {v[i-1]}

    def _arcs(self, v):
        """Ordered U menus in the gaps. Use lifted coordinates across the seam."""
        v = _indices(v, set(self.v_sites))
        sites = [x for x in self.v_sites if x in v]
        w = 2*self.b + 1
        if len(sites) not in (w, w+1):
            raise ValueError("Wrong number of V sites")
        arcs = []
        for x, y in zip(sites, sites[1:] + [sites[0]+self.levels]):
            if y-x == 20:
                continue
            if y-x not in (40, 50, 60):
                raise ValueError("Invalid V gap")
            slots = tuple(i for i in range(x+2*self.a+1, y-2*self.a) if i % 6 == 3)
            if not slots:
                raise ValueError("No U site fits")
            arcs.append(slots)
        if len(arcs) != w:
            raise ValueError("Wrong number of U runs")
        return v, tuple(arcs)

    def supports(self, v=None):
        """Stream all feasible raw supports, optionally with fixed V sites."""
        for sites in self.v_patterns() if v is None else (v,):
            fixed, arcs = self._arcs(sites)
            choices = [_selections(slots, self.a) for slots in arcs]
            for selection in product(*choices):
                yield fixed.union(x % self.levels for group in selection for x in group)

    def runs(self, row):
        """Check feasibility and return the cyclic monochromatic runs.

        The first site of each run and the last site of each run give
        two minimal supports. Their interpolation laws can be averaged.
        """
        sites = _indices(row, set(self.u_sites + self.v_sites))
        v, arcs = self._arcs(sites.intersection(self.v_sites))
        u = sites - v
        used = set()
        for slots in arcs:
            chosen = tuple(i for i in slots if i % self.levels in u)
            if chosen not in _selections(slots, self.a):
                raise ValueError("An arc needs a nonempty separated U selection")
            used.update(i % self.levels for i in chosen)
        if used != u:
            raise ValueError("A U site is too close to V")
        ordered = [i for i in range(self.levels) if i in sites]
        first = next(j for j, i in enumerate(ordered)
                     if i in v and ordered[j-1] in u)
        groups = []
        for i in ordered[first:] + ordered[:first]:
            if not groups or (i in v) != (groups[-1][0] in v):
                groups.append([])
            groups[-1].append(i)
        return tuple(map(tuple, groups))

    def equation_count(self, v):
        """Least number of ordinary root sets covering this fixed-V family."""
        _, arcs = self._arcs(v)
        return prod((len(slots)+1)//2 for slots in arcs)

    def equations(self, v):
        """Disjoint optimal cover. Each MaskProgram acts on raw site bits.

        Test program(program.frame.C(*row)) against program.frame.C().
        There is no auxiliary variable. The entire V support is enforced.
        """
        fixed, arcs = self._arcs(v)
        n = self.levels
        frame = Frame(self.u_sites + self.v_sites)
        c = frame.C
        available = {x % n for slots in arcs for x in slots}
        absent = frame.universe - available - fixed
        conflict = {(x % n, y % n) for slots in arcs for x, y in combinations(slots, 2)
                    if y-x <= 2*self.a}
        close = _edge_term(frame, conflict)
        for starts in product(*(range(0, len(slots), 2) for slots in arcs)):
            required, forbidden, empty = set(fixed), set(absent), set()
            for slots, i in zip(arcs, starts):
                forbidden.update(x % n for x in slots[:i])
                if i+1 == len(slots):
                    required.add(slots[i] % n)
                else:
                    empty.add((slots[i] % n, slots[i+1] % n))
            edges = (_edge_term(frame, empty), c(), c(), close)
            yield MaskProgram(frame, edges, (c(*required), c(*forbidden)))

    def affine_equation(self):
        """One equation in expanded coordinates with an integer affine decoder.

        A prefix chooses a V pattern. Local bits record departures from
        the first option of a U arc. They require that exact prefix and
        are mutually exclusive inside each arc.
        """
        patterns = tuple(self.v_patterns())
        columns = [None] * (len(patterns)-1)
        implies = {(i, i-1) for i in range(1, len(patterns)-1)}
        excludes = set()
        bases, charts = [], {}
        for j, v in enumerate(patterns):
            _, arcs = self._arcs(v)
            base = set(v)
            groups = []
            for slots in arcs:
                menu = [frozenset(x % self.levels for x in option)
                        for option in _selections(slots, self.a)]
                base.update(menu[0])
                start = len(columns)
                columns.extend((other - menu[0], menu[0] - other) for other in menu[1:])
                indices = range(start, len(columns))
                excludes.update(combinations(indices, 2))
                for i in indices:
                    if j:
                        implies.add((i, j-1))
                    if j+1 < len(patterns):
                        excludes.add((i, j))
                groups.append((frozenset().union(*menu), dict(zip(menu[1:], indices)), menu[0]))
            charts[v] = (j, tuple(groups))
            bases.append(frozenset(base))
        for i, (x, y) in enumerate(zip(bases, bases[1:])):
            columns[i] = (y-x, x-y)
        frame = Frame(range(len(columns)))
        zero = frame.C()
        edges = (zero, zero, _edge_term(frame, implies), _edge_term(frame, excludes))
        program = MaskProgram(frame, edges, (zero, zero))
        return AffineSupportCode(program, bases[0], tuple(columns), self.v_sites, charts)

    def basis(self, *, minimal=False):
        """Integral basis of global support differences, including all V choices.

        (i, None) represents a unit. (i, j) represents e_i - e_j.
        """
        def block(sites, constant):
            if constant:
                return tuple(zip(sites, sites[1:]))
            return tuple((i, None) for i in sites)

        return block(self.u_sites, minimal or self.a == 9) + block(self.v_sites, minimal)

    def flag(self, *, minimal=False):
        """Canonical stages as (cumulative rank, cumulative Gram determinant)."""
        length = self.periods
        if minimal:
            return ((5*length-1, 5*length), (7*length-2, 10*length**2))
        if self.a == 9:
            return ((2*length, 1), (7*length-1, 5*length))
        return ((7*length, 1),)


@dataclass(frozen=True)
class AffineSupportCode:
    """A fixed category program and signed differences on physical sites."""
    program: MaskProgram
    origin: frozenset
    columns: tuple
    v_sites: tuple
    charts: dict

    def decode(self, bits):
        """Evaluate the affine map on a root. Check the equation separately."""
        values = {i: 1 for i in self.origin}
        for j in _indices(bits, self.program.frame.universe):
            plus, minus = self.columns[j]
            for i in plus:
                values[i] = values.get(i, 0) + 1
            for i in minus:
                values[i] = values.get(i, 0) - 1
        if any(x not in (0, 1) for x in values.values()):
            raise ValueError("Nonbinary image outside the root set")
        return frozenset(i for i, x in values.items() if x)

    def encode(self, row):
        """Return the unique root for a feasible raw row."""
        row = frozenset(row)
        v = row.intersection(self.v_sites)
        if v not in self.charts or any(type(i) is not int for i in row):
            raise ValueError("Invalid support")
        j, groups = self.charts[v]
        bits = set(range(j))
        for sites, indices, default in groups:
            selection = row & sites
            if selection != default:
                if selection not in indices:
                    raise ValueError("Invalid U choice")
                bits.add(indices[selection])
        if self.decode(bits) != row:
            raise ValueError("Extraneous sites")
        return frozenset(bits)


def main():
    for a in (7, 8, 9):
        model = MinimumSupports(a, 1)
        v = {5, 55, 95}
        print("A =", a, "supports", model.size_polynomial(1),
              "components", model.size_polynomial(-1),
              "equations for V = 5,55,95", model.equation_count(v),
              "flag", model.flag())


if __name__ == "__main__":
    main()
