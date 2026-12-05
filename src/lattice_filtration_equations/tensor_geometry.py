"""XCI: factored Euclidean tensors and the two Barnes--Wall integer slices."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property
from math import prod
from .transformations import Lattice


def _index(i, n):
    if type(i) is not int or not 0 <= i < n:
        raise IndexError("Coordinate out of range")


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _integral(x):
    if type(x) not in (int, F) or F(x).denominator != 1:
        raise ValueError("Expected integral coordinates")
    return int(x)


def _sparse_norm(model, coordinates, max_pairs):
    _budget(max_pairs)
    values = []
    for i, x in coordinates.items():
        _index(i, model.rank)
        x = _integral(x)
        if x:
            values.append((i, x))
    if len(values) ** 2 > max_pairs:
        raise ValueError("Sparse quadratic form exceeds pair budget")
    return sum((x * model.gram_entry(i, j) * y
                for i, x in values for j, y in values), F(0))


def _expand_det(factors, max_bits):
    _budget(max_bits)
    bound = 1 + sum(e * max(d.numerator.bit_length(), d.denominator.bit_length())
                    for d, e in factors if d != 1 and e)
    if bound > max_bits:
        raise ValueError("Determinant expansion exceeds bit budget")
    return prod((d ** e for d, e in factors if d != 1 and e), start=F(1))


def _dense(model, name, max_entries, entry):
    _budget(max_entries)
    n = model.rank
    if n * n > max_entries:
        raise ValueError("Dense matrix exceeds entry budget")
    return Lattice(name, tuple(tuple(entry(i, j) for j in range(n)) for i in range(n)))


@dataclass(frozen=True)
class TensorProduct:
    """Ordered runs of rational Euclidean lattice factors.

    Repeated factors are stored once. Lexicographic coordinates have
    the rightmost factor varying fastest.
    """
    runs: tuple

    def __post_init__(self):
        runs = tuple(tuple(run) for run in self.runs)
        if not runs or any(len(run) != 2 or not isinstance(run[0], Lattice)
                           or type(run[1]) is not int or run[1] < 1 for run in runs):
            raise ValueError("Expected nonempty (Lattice, positive integer count) runs")
        if (sum(k for _, k in runs) > 4096
                or sum(c.rank.bit_length() * k for c, k in runs) > 16384):
            raise ValueError("Tensor factor or rank bit budget exceeded")
        object.__setattr__(self, "runs", runs)

    @cached_property
    def rank(self):
        return prod(c.rank ** k for c, k in self.runs)

    @cached_property
    def determinant_factors(self):
        return tuple((c.det_squared, k * (self.rank // c.rank)) for c, k in self.runs)

    def det_squared(self, *, max_bits=1_000_000):
        return _expand_det(self.determinant_factors, max_bits)

    def gram_entry(self, i, j):
        _index(i, self.rank)
        _index(j, self.rank)
        result = F(1)
        for c, k in reversed(self.runs):
            if c.rank == 1:
                result *= c.gram[0][0] ** k
                continue
            for _ in range(k):
                i, a = divmod(i, c.rank)
                j, b = divmod(j, c.rank)
                result *= c.gram[a][b]
                if not result:
                    return result
        return result

    def sparse_norm_squared(self, coordinates, *, max_pairs=1_000_000):
        return _sparse_norm(self, coordinates, max_pairs)

    def dual(self):
        return TensorProduct(tuple((c.dual(), k) for c, k in self.runs))

    def materialize(self, *, name="tensor", max_entries=4096):
        return _dense(self, name, max_entries, self.gram_entry)


def tensor_product(*lattices):
    return TensorProduct(tuple((c, 1) for c in lattices))


def tensor_power(lattice, level):
    if not isinstance(lattice, Lattice):
        raise TypeError("Expected a Lattice")
    if type(level) is not int or level < 0:
        raise ValueError("Expected a nonnegative integer tensor level")
    if level == 0:
        return TensorProduct(((Lattice("tensor-unit", ((1,),)), 1),))
    return TensorProduct(((lattice, level),))


@dataclass(frozen=True)
class BarnesWall:
    """Paper 1, Definition 41.4: L_l or L'_l, in physical integer coordinates.

    A row indexed by a mask A is 2^floor((|A|+1-e)/2) times the
    indicator of all physical indices disjoint from A, e=0 or 1.
    This is not the ordinary tensor power of the rank-two integer slice.
    """
    level: int
    prime: bool = False

    def __post_init__(self):
        if type(self.level) is not int or not 0 <= self.level <= 4096:
            raise ValueError("Expected integer level from 0 to 4096")
        if type(self.prime) is not bool:
            raise ValueError("Expected a Boolean prime flag")

    @cached_property
    def rank(self):
        return 1 << self.level

    def _weight(self, mask):
        return (mask.bit_count() + 1 - int(self.prime)) // 2

    def basis_entry(self, mask, physical_index):
        _index(mask, self.rank)
        _index(physical_index, self.rank)
        return 0 if mask & physical_index else 1 << self._weight(mask)

    def gram_entry(self, a, b):
        _index(a, self.rank)
        _index(b, self.rank)
        exponent = self._weight(a) + self._weight(b) + self.level - (a | b).bit_count()
        return F(1 << exponent)

    def dual_gram_entry(self, a, b):
        """Inverse of the Gram in the same dual coefficient order."""
        _index(a, self.rank)
        _index(b, self.rank)
        exponent = (a & b).bit_count() - self._weight(a) - self._weight(b)
        return (-1 if (a ^ b).bit_count() % 2 else 1) * F(2) ** exponent

    @cached_property
    def determinant_exponent(self):
        """Squared covolume is 2^exponent (not expanded)."""
        if self.level == 0:
            return 0
        return (self.level + (-1 if self.prime else 1)) * (self.rank // 2)

    @property
    def determinant_factors(self):
        return ((F(2), self.determinant_exponent),)

    def det_squared(self, *, max_bits=1_000_000):
        return _expand_det(self.determinant_factors, max_bits)

    def sparse_norm_squared(self, coefficients, *, max_pairs=1_000_000):
        """Norm from sparse integral coefficients in the displayed basis."""
        return _sparse_norm(self, coefficients, max_pairs)

    def materialize(self, *, name="Barnes-Wall", max_entries=4096):
        return _dense(self, name, max_entries, self.gram_entry)

    def basis(self, *, max_entries=4096):
        _budget(max_entries)
        n = self.rank
        if n * n > max_entries:
            raise ValueError("Dense matrix exceeds entry budget")
        return tuple(tuple(self.basis_entry(a, b) for b in range(n)) for a in range(n))

    def _vector(self, vector, max_coordinates):
        _budget(max_coordinates)
        if self.rank > max_coordinates:
            raise ValueError("Vector expansion exceeds coordinate budget")
        # Bound consumption even for a malformed or unbounded iterable.
        from itertools import islice
        v = tuple(_integral(x) for x in islice(vector, self.rank + 1))
        if len(v) != self.rank:
            raise ValueError("Wrong vector length")
        return v

    def encode(self, coefficients, *, max_coordinates=4096):
        """Map integer basis coefficients to physical coordinates by subset sums."""
        v = self._vector(coefficients, max_coordinates)
        y = [x << self._weight(a) for a, x in enumerate(v)]
        for j in range(self.level):
            bit = 1 << j
            for a in range(self.rank):
                if a & bit:
                    y[a] += y[a ^ bit]
        return tuple(reversed(y))

    def decode(self, physical_vector, *, max_coordinates=4096):
        """Inverse subset transform; reject physical vectors outside this lattice."""
        v = self._vector(physical_vector, max_coordinates)
        y = list(reversed(v))
        for j in range(self.level):
            bit = 1 << j
            for a in range(self.rank):
                if a & bit:
                    y[a] -= y[a ^ bit]
        out = []
        for a, x in enumerate(y):
            q, r = divmod(x, 1 << self._weight(a))
            if r:
                raise ValueError("Physical vector is not in this Barnes-Wall lattice")
            out.append(q)
        return tuple(out)

    def contains(self, vector, *, max_coordinates=4096):
        v = self._vector(vector, max_coordinates)
        try:
            self.decode(v, max_coordinates=max_coordinates)
        except ValueError:
            return False
        return True

    def _binary_scale_exponent(self):
        if not self.prime or self.level < 2 or self.level % 2:
            raise ValueError("Binary normalization requires a prime positive even level")
        return (self.level - 2) // 2

    def binary_gram_entry(self, a, b):
        """Lemma 41.5 normalization, G = 2^(-(l-2)/2) Gram(L'_l)."""
        k = self._binary_scale_exponent()
        return self.gram_entry(a, b) / (1 << k)

    def binary_dual_gram_entry(self, a, b):
        k = self._binary_scale_exponent()
        return self.dual_gram_entry(a, b) * (1 << k)

    @property
    def binary_discriminant_rank(self):
        """Rank of the elementary binary discriminant group, by the chapter proof."""
        self._binary_scale_exponent()
        return self.rank // 2

    def binary_lattice(self, *, name="Barnes-Wall-binary", max_entries=4096):
        self._binary_scale_exponent()
        return _dense(self, name, max_entries, self.binary_gram_entry)


def barnes_wall_lattice(level, *, prime=False):
    return BarnesWall(level, prime)


def main():
    H = Lattice("H", ((2, 1), (1, 2)))
    tensor = tensor_power(H, 30)
    print("tensor rank:", tensor.rank, "determinant factors:", tensor.determinant_factors)
    bw = BarnesWall(4, True)
    print("Barnes-Wall rank:", bw.rank, "binary discriminant rank:", bw.binary_discriminant_rank)
    assert bw.binary_lattice().det_squared == 2 ** bw.binary_discriminant_rank
    print("level two prime basis:", BarnesWall(2, True).basis())


if __name__ == "__main__":
    main()
