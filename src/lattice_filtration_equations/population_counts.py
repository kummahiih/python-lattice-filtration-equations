"""CCI. Recover the possible populations of a marked diagonal experiment.

Counts are in frame order. Weights are in stage order, as in
filtration_words.experiment. No tickets or outcome columns are expanded.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from sympy import integer_nthroot

from .categorical_foundations import Frame
from .filtration_words import _chain, read_word


@dataclass(frozen=True)
class PopulationCounts:
    population: int
    counts: tuple[int, ...]
    weights: tuple[int, ...]

    @property
    def unlabelled(self) -> int:
        return self.population - sum(self.counts)


def _positive_integer(value):
    if type(value) is Fraction and value.denominator == 1:
        value = int(value.numerator)
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integral squared measurement")
    return value


def _block_length_squared(quotient_det_squared, width):
    length, exact = integer_nthroot(_positive_integer(quotient_det_squared), width)
    if not exact:
        raise ValueError("Squared quotient covolume is not a perfect block power")
    return int(length)


@dataclass(frozen=True)
class CountFamily:
    """All positive integer multiples of the smallest compatible experiment."""

    labels: tuple
    minimum: PopulationCounts

    def at_population(self, population: int) -> PopulationCounts:
        """Recover the counts and ticket weights at a proposed population."""
        if type(population) is not int or population < 1:
            raise ValueError("Population must be a positive integer")
        scale, remainder = divmod(population, self.minimum.population)
        if remainder:
            raise ValueError("Population must be a multiple of the common denominator")
        return PopulationCounts(population, tuple(scale * h for h in self.minimum.counts),
                                tuple(scale * w for w in self.minimum.weights))

    def _with_count(self, base: int, count: int, reading: str) -> PopulationCounts | None:
        """Solve base * scale = count for a positive integral scale."""
        if base == 0:
            if count == 0:
                return None
        else:
            scale, remainder = divmod(count, base)
            if scale > 0 and not remainder:
                return self.at_population(scale * self.minimum.population)
        raise ValueError(f"{reading} is incompatible with the probability roots")

    def with_unlabelled(self, count: int) -> PopulationCounts | None:
        """Use the exact number of outcomes carrying no label.

        Return None if every scale fits. Incompatible data raise ValueError.
        """
        if type(count) is not int or count < 0:
            raise ValueError("Unlabelled count must be a nonnegative integer")
        return self._with_count(self.minimum.unlabelled, count, "Unlabelled count")

    def with_squared_length(self, label, length_squared) -> PopulationCounts | None:
        """Use one marked axis's squared length, including the unit offset.

        Return None if every scale fits. Incompatible data raise ValueError.
        """
        base = self.minimum.counts[self.labels.index(label)]
        count = _positive_integer(length_squared) - 1
        return self._with_count(base, count, "Squared length")

    def with_quotient(self, label, quotient_det_squared) -> PopulationCounts | None:
        """Use the squared quotient covolume of the block containing label.

        Its orthogonal axes have equal lengths. As for with_squared_length,
        None means every scale fits and ValueError means none does.
        """
        base = self.minimum.counts[self.labels.index(label)]
        width = self.minimum.counts.count(base)
        return self.with_squared_length(label, _block_length_squared(quotient_det_squared, width))


def recover_counts(frame: Frame, stages, probability_roots, *, exhaustive=False) -> CountFamily:
    """Classify disjoint uniform experiments with the given marked stages.

    Supply exact nonnegative int or Fraction roots in frame order. Each
    outcome reports at most one label, or exactly one if exhaustive=True.
    The diagonal Gram has entries one plus the label counts.
    """
    stages = _chain(frame, stages)
    roots = tuple(probability_roots)
    if type(exhaustive) is not bool:
        raise ValueError("exhaustive must be a boolean")
    if len(roots) != len(frame.labels) or any(type(p) not in (int, Fraction) for p in roots):
        raise ValueError("Supply one int or Fraction per label in frame order")

    # Fraction may keep fixed-width integer components. Convert before scaling.
    fractions = tuple((int(p.numerator), int(p.denominator)) for p in roots)
    if any(a < 0 for a, _ in fractions):
        raise ValueError("Probability roots must be nonnegative")
    population = lcm(*(b for _, b in fractions))
    counts = tuple(a * (population // b) for a, b in fractions)
    total = sum(counts)
    if total > population or (exhaustive and total != population):
        raise ValueError("Root sum must equal one" if exhaustive else "Root sum exceeds one")

    by_label = dict(zip(frame.labels, counts))
    previous = 0
    weights = []
    for before, after in zip(stages, stages[1:]):
        block = {by_label[v] for v in after - before}
        if len(block) != 1:
            raise ValueError("Labels entering together must have equal roots")
        height = block.pop()
        if weights and height <= previous:
            raise ValueError("Roots must increase strictly between blocks")
        weights.append(height - previous)
        previous = height
    return CountFamily(frame.labels, PopulationCounts(population, counts, tuple(weights)))


def main():
    frame = Frame("abcd")
    word = read_word(frame, "abcdb")
    for counts, population in (((1, 2, 2, 2), 7), ((0, 1, 1, 1), 46)):
        roots = tuple(Fraction(h, population) for h in counts)
        family = recover_counts(frame, word.stages, roots)
        print("Roots", roots)
        print("Minimum", family.minimum)
        print("At twice the population", family.at_population(2 * population))
        print("With squared length 5 at b", family.with_squared_length("b", 5))


if __name__ == "__main__":
    main()
