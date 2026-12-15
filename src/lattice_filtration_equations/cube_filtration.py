"""CLXXII. Partial Walsh projections on integer functions on the Boolean cube.

The vector index is a vertex bit mask. Column indices in the common
triangular basis are subset masks, in the same integer order.
"""
from dataclasses import dataclass
from math import comb


@dataclass(frozen=True)
class CubeStage:
    """All sign projections for every subset of at most depth coordinates."""
    bits: int
    depth: int

    def __post_init__(self):
        if (type(self.bits) is not int or type(self.depth) is not int
                or not 0 <= self.depth <= self.bits):
            raise ValueError("Expected integer depth from zero through the bit count")

    @property
    def profile(self):
        """(Smith factor, multiplicity) pairs including units, compressed."""
        pairs = tuple((1 << j, comb(self.bits, j)) for j in range(self.depth))
        last = (1 << self.bits) - sum(m for _, m in pairs)
        return pairs + ((self.exponent, last),)

    @property
    def exponent(self):
        return 1 << self.depth

    @property
    def log_index(self):
        """Base-two logarithm of the index in the integer coordinate lattice."""
        return sum((factor.bit_length()-1)*m for factor, m in self.profile)

    @property
    def index(self):
        """Exact index. The integer itself takes log_index + 1 bits."""
        return 1 << self.log_index

    @property
    def step_rank(self):
        """Dimension over F_2 of previous/current. Zero at the initial stage."""
        return self.profile[-1][1] if self.depth else 0

    def _weight(self, subset):
        return 1 << min(self.depth, subset.bit_count())

    def _coordinates(self, vector):
        v = list(vector)
        if len(v) != 1 << self.bits or any(type(a) is not int for a in v):
            raise ValueError("Expected an integer vector indexed by all vertices")
        # Invert the subset sum transform, one bit at a time.
        for i in range(self.bits):
            bit = 1 << i
            for mask in range(len(v)):
                if mask & bit:
                    v[mask] -= v[mask ^ bit]
        for mask, a in enumerate(v):
            v[mask], remainder = divmod(a, self._weight(mask))
            if remainder:
                return None
        return tuple(v)

    def coordinates(self, vector):
        """Integral coordinates in the stage basis. Reject a nonmember."""
        result = self._coordinates(vector)
        if result is None:
            raise ValueError("Nonintegral projection at the requested depth")
        return result

    def contains(self, vector):
        """Return membership for a well-formed integer vector."""
        return self._coordinates(vector) is not None

    def basis(self, *, max_rank=256):
        """Dense column basis for small examples. Set a materialization budget."""
        n = 1 << self.bits
        if type(max_rank) is not int or n > max_rank:
            raise ValueError("Dense basis exceeds the specified rank budget")
        return tuple(tuple(self._weight(t) if x & t == t else 0 for t in range(n))
                     for x in range(n))


def main():
    vector = (2, 0, 0, 0)
    for k in range(3):
        stage = CubeStage(2, k)
        print("depth", k, "index", stage.index, "exponent", stage.exponent,
              "contains", vector, stage.contains(vector))


if __name__ == "__main__":
    main()
