"""CXXVIII: orthogonal cell distance moments along canonical slope stages."""
from dataclasses import dataclass
from fractions import Fraction as F

from .cell_concentration import _orthogonal_diagonal
from .distance_moments import DistanceMoments, orthogonal_distance_moments
from .dual_examples import RationalStage, rational_filtration
from .transformations import Lattice


@dataclass(frozen=True)
class SlopeStageMoments:
    """Canonical quotient stage and its additive distance contributions."""

    stage: RationalStage
    axes: tuple[int, ...]
    squared_axis_length: F
    mean: F
    variance: F
    mean_share: F
    variance_share: F

    @property
    def rank(self):
        return self.stage.quotient_rank


@dataclass(frozen=True)
class FiltrationDistanceMoments:
    """Canonical stages, whole-cell moments and effective concentration rank."""

    filtration: tuple[RationalStage, ...]
    stages: tuple[SlopeStageMoments, ...]
    total: DistanceMoments
    effective_rank: F

    def verify(self, lattice):
        """Replay the supplied profile in the actual orthogonal chart.

        Reject nonexact and mutable witnesses before comparing numerical
        equality; a profile is not itself a transformation certificate.
        """
        try:
            if (type(self.filtration) is not tuple
                    or type(self.stages) is not tuple
                    or type(self.total) is not DistanceMoments
                    or type(self.effective_rank) not in (int, F)
                    or any(type(x) not in (int, F) for x in
                           (self.total.mean, self.total.variance, self.total.maximum))):
                return False
            for stage in self.filtration:
                if not _exact_stage(stage):
                    return False
            for record in self.stages:
                if (type(record) is not SlopeStageMoments
                        or not _exact_stage(record.stage)
                        or type(record.axes) is not tuple
                        or any(type(i) is not int for i in record.axes)
                        or any(type(x) not in (int, F) for x in
                               (record.squared_axis_length, record.mean,
                                record.variance, record.mean_share,
                                record.variance_share))):
                    return False
            return orthogonal_filtration_moments(lattice) == self
        except (ValueError, TypeError, AttributeError, IndexError,
                ArithmeticError, NotImplementedError):
            return False

    @property
    def relative_variance(self):
        return self.total.variance/self.total.mean**2


def _exact_stage(stage):
    return (type(stage) is RationalStage
            and type(stage.basis) is tuple
            and all(type(row) is tuple
                    and all(type(x) in (int, F) for x in row)
                    for row in stage.basis)
            and type(stage.det_squared) in (int, F)
            and (stage.quotient_det_squared is None
                 or type(stage.quotient_det_squared) in (int, F))
            and type(stage.quotient_rank) is int)


def orthogonal_filtration_moments(lattice):
    """Decompose uniform Voronoi-cell distance moments by canonical quotients.

    Requires a supplied orthogonal rational Gram matrix. Axis labels are
    zero-based original coefficient indices, not indices in the sorted flag.
    Independence applies to the orthogonal quotient blocks only.
    """
    g = _orthogonal_diagonal(lattice)
    n = len(g)
    flag = rational_filtration(lattice.gram)
    total = orthogonal_distance_moments(lattice)
    units = {tuple(int(j == i) for j in range(n)): i for i in range(n)}
    seen = set()
    previous_weight = F(0)
    records = []
    for previous, stage in zip(flag, flag[1:]):
        if stage.basis[:previous.rank] != previous.basis:
            raise ArithmeticError("Canonical stage is not a prefix extension")
        added = stage.basis[previous.rank:]
        if not added or any(row not in units for row in added):
            raise ArithmeticError("Expected orthogonal coordinate generators")
        axes = tuple(units[row] for row in added)
        m = len(axes)
        w = g[axes[0]]
        if (len(set(axes)) != m or seen.intersection(axes)
                or m != stage.quotient_rank or w <= previous_weight
                or any(g[i] != w for i in axes)
                or stage.quotient_det_squared != w**m
                or stage.det_squared != previous.det_squared*w**m):
            raise ArithmeticError("Inconsistent canonical orthogonal stage")
        seen.update(axes)
        previous_weight = w
        mean = m*w/12
        variance = m*w*w/180
        records.append(SlopeStageMoments(stage, axes, w, mean, variance,
                                        mean/total.mean, variance/total.variance))
    effective = sum(g)**2/sum(w*w for w in g)
    if (seen != set(range(n))
            or sum(s.mean for s in records) != total.mean
            or sum(s.variance for s in records) != total.variance
            or not 1 <= effective <= n
            or total.variance/total.mean**2 != F(4, 5)/effective):
        raise ArithmeticError("Filtration distance moments do not reconcile")
    return FiltrationDistanceMoments(flag, tuple(records), total, effective)


def main():
    for g in ((1, 1, 1, 1), (4, 1, 16, 4), (1, 1, 1, 100)):
        lattice = Lattice("orthogonal", tuple(
            tuple(x if i == j else 0 for j in range(len(g)))
            for i, x in enumerate(g)))
        profile = orthogonal_filtration_moments(lattice)
        print(f"Gram diagonal {g}: effective rank={profile.effective_rank}")
        for s in profile.stages:
            print(f"  axes={s.axes}, mean share={s.mean_share}, "
                  f"variance share={s.variance_share}")


if __name__ == "__main__":
    main()
