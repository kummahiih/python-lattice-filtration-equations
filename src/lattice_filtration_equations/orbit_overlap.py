"""CCXX. Whole-period translates of the phase spans of minimal sieve supports."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from .advanced_examples import matmul, transpose
from .coupled_examples import certify_flag, units
from .equations import filtration_equations
from .filtration import canonical_filtration
from .quantum_supports import MinimumSupports
from .sieve_overlap import SITES


@dataclass(frozen=True)
class PeriodOrbit:
    """One occupied site per run, so the phase span is a coordinate space."""
    model: MinimumSupports
    sites: tuple[int, ...]

    def __post_init__(self):
        sites = tuple(self.sites)
        if any(type(x) is not int for x in sites) or len(set(sites)) != len(sites):
            raise ValueError("Expected distinct integer sites")
        if any(len(run) != 1 for run in self.model.runs(sites)):
            raise ValueError("Use exactly one site per run")
        object.__setattr__(self, "sites", tuple(sorted(sites)))

    @property
    def overlaps(self):
        """Squared Hilbert–Schmidt overlaps with the original coordinate inclusion."""
        sites = set(self.sites)
        return tuple(sum((x + 30*t) % self.model.levels in sites for x in sites)
                     for t in range(self.model.periods))

    @property
    def moments(self):
        row = self.overlaps
        return self.model.periods * row[0], self.model.periods * sum(row)

    @property
    def rank_bounds(self):
        """Cauchy, then Dawson–Sankoff rounded to a whole number of periods."""
        first, second = self.moments
        k = second // first
        periods = self.model.periods
        bound = Fraction((2*k+1)*first - second, k*(k+1))
        return Fraction(first**2, second), periods * ceil(bound / periods)

    @property
    def profile(self):
        """The nonempty residue sizes, each repeated L times in the Gram diagonal."""
        return tuple(sorted(Counter(x % 30 for x in self.sites).values()))

    @property
    def stages(self):
        # Coordinates are covered sites in increasing order. One column per site
        # records every occurrence of that site among all tagged translates.
        counts = Counter(x % 30 for x in self.sites)
        hits = [counts[x % 30] for x in range(self.model.levels) if x % 30 in counts]
        gram = tuple(tuple(c if i == j else 0 for j in range(len(hits)))
                     for i, c in enumerate(hits))
        return canonical_filtration(gram)


def five_period_orbit():
    return PeriodOrbit(MinimumSupports(7, 1), SITES)


def equal_overlaps():
    """Two supports sharing all V sites and the complete row of period overlaps."""
    model = MinimumSupports(7, 3)
    common = (5, 21, 55, 75, 95, 145, 165, 185, 235, 255, 275)
    return (PeriodOrbit(model, common + (111, 207, 291)),
            PeriodOrbit(model, common + (117, 213, 315)))


def evaluation_flags():
    """Certify both integral polynomial bases in the original coefficient chart."""
    rows = tuple((1, y, y*y) for y in SITES[::2])
    gram = matmul(transpose(rows), rows)
    # Basis vectors are rows in certify_flag. Replace Y² by Y² − Y.
    changed = ((1, 0, 0), (0, 1, 0), (0, -1, 1))
    return tuple(certify_flag(gram, basis, (0, 1, 2, 3))
                 for basis in (units(3), changed))


def main():
    for orbit in (five_period_orbit(), *equal_overlaps()):
        stages = orbit.stages
        print("Period overlaps", orbit.overlaps)
        print("Moments", orbit.moments, "rank bounds", *orbit.rank_bounds)
        print("Residue sizes", orbit.profile, "ranks", tuple(s.rank for s in stages))
        print(filtration_equations(stages).chain)
    for flag in evaluation_flags():
        print("Canonical", flag.canonical, "squared volumes", *flag.cumulative_det_squared)


if __name__ == "__main__":
    main()
