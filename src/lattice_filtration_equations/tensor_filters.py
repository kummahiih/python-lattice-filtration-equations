"""CCX. Which marked stages and flags can two diagonal tensor factors give?"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

from .categorical_foundations import Frame
from .discard_roots import meet, seal
from .filter_arrows import FilterNetwork, stage_network
from .filtration import canonical_filtration
from .semantics import context_equal
from .tensor_geometry import tensor_product
from .transformations import Lattice


def _diagonal(weights):
    return tuple(tuple(x if i == j else 0 for j in range(len(weights)))
                 for i, x in enumerate(weights))


def _marked(gram, labels, frame=None):
    stages = canonical_filtration(gram)
    # The diagonal solver reorders unit vectors. Keep the original axis names.
    names = tuple(labels[v.index(1)] for v in stages[-1].basis)
    return stage_network(stages, names=names, frame=frame)


def _blocks(net):
    return tuple((after, after - before)
                 for before, after in zip(net.prefixes, net.prefixes[1:]))


@dataclass(frozen=True)
class TensorFilter:
    """Compare the factor prerequisites and the actual metric on one frame."""

    left: FilterNetwork
    right: FilterNetwork
    grid: object
    metric: FilterNetwork

    def violations(self, selected):
        """Return the closed term of missing factor prerequisites."""
        frame = self.metric.frame
        x = frozenset(selected)
        if not x <= frame.universe:
            raise ValueError("Selection outside the tensor basis")
        choice = frame.C(*x)
        return meet((frame.C(*frame.labels) - choice) * choice, self.grid)

    def realize(self, selected):
        """Give two integral Gram diagonals and a squared-length cutoff for a root."""
        x = frozenset(selected)
        if not context_equal(self.violations(x), self.metric.frame.C()):
            raise ValueError("Selection violates a factor prerequisite")
        rows, cols = _blocks(self.left), _blocks(self.right)
        n, m = len(rows), len(cols)
        step = n + 1
        a, b = {}, {}
        for i, (_, row) in enumerate(rows, 1):
            width = sum(not x.isdisjoint(product(row, col)) for _, col in cols)
            for u in row:
                a[u] = 2 ** ((m - width) * step + i)
        for j, (_, col) in enumerate(cols, 1):
            for v in col:
                b[v] = 2 ** (j * step)
        return (tuple(a[u] for u in sorted(a)), tuple(b[v] for v in sorted(b)),
                2 ** (m * step + n))


def tensor_filter(left, right, *, frame=None, max_cells=64):
    """Use positive integer squared lengths. Pair labels are one-based input indices."""
    left, right = tuple(left), tuple(right)
    if type(max_cells) is not int or max_cells < 1 or len(left)*len(right) > max_cells:
        raise ValueError("Tensor grid exceeds cell budget")
    if not left or not right or any(type(x) is not int or x <= 0 for x in left + right):
        raise ValueError("Expected two nonempty positive integer diagonals")

    g, h = _diagonal(left), _diagonal(right)
    rows, cols = range(1, len(left)+1), range(1, len(right)+1)
    a, b = _marked(g, rows), _marked(h, cols)
    labels = tuple(product(rows, cols))
    if frame is None:
        frame = Frame(labels)
    tensor = tensor_product(Lattice("A", g), Lattice("B", h))
    # Integer diagonal factors make every product integral and every cross term zero.
    weights = tuple(tensor.gram_entry(i, i).numerator for i in range(tensor.rank))
    metric = _marked(_diagonal(weights), labels, frame)

    c = frame.C
    graph = c()
    for (p, row), (q, col) in product(_blocks(a), _blocks(b)):
        graph = graph + c(*product(p, q)) * c(*product(row, col))
    return TensorFilter(a, b, seal(frame, graph), metric)


_CELLS = tuple(product(range(1, 4), repeat=2))
_CYCLE = (((1, 2), (2, 1)), ((2, 3), (3, 2)), ((3, 1), (1, 3)))


def trial_flag(times, *, frame=None):
    """Encode nine row-major arrival times without assuming a tensor factorization."""
    times = tuple(times)
    if (len(times) != 9 or any(type(t) is not int or not 1 <= t <= 9 for t in times)
            or set(times) != set(range(1, max(times)+1))):
        raise ValueError("Expected nine consecutive stage labels starting at one, allowing ties")
    entry = dict(zip(_CELLS, times))
    for (i, j), t in entry.items():
        if (i > 1 and entry[i-1, j] >= t) or (j > 1 and entry[i, j-1] >= t):
            raise ValueError("Stages must increase strictly along rows and columns")
    return _marked(_diagonal(times), _CELLS, frame)


def cycle_tests(net):
    """Ask for all three comparisons in each direction on a marked 3 by 3 flag."""
    if net.frame.universe != frozenset(_CELLS):
        raise ValueError("Expected a 3 by 3 flag")
    zero = net.frame.C()
    reverse = tuple((v, u) for u, v in _CYCLE)
    return (context_equal(net.missing(_CYCLE), zero),
            context_equal(net.missing(reverse), zero))


def _flags(done=frozenset(), blocks=()):
    """All simultaneous arrivals for three strictly ordered rows and columns."""
    if len(done) == 9:
        entry = {cell: t for t, block in enumerate(blocks, 1) for cell in block}
        yield tuple(entry[cell] for cell in _CELLS)
        return
    ready = [(i, j) for i, j in _CELLS if (i, j) not in done
             and (i == 1 or (i-1, j) in done) and (j == 1 or (i, j-1) in done)]
    for size in range(1, len(ready)+1):
        for block in combinations(ready, size):
            yield from _flags(done.union(block), blocks + (block,))


def census():
    """Map row-major entry times to two Gram diagonals, or None for a contradiction."""
    witnesses = {}
    for u, v, x, y in product(range(1, 6), repeat=4):
        a, b = (1, 2**u, 2**(u+v)), (1, 2**x, 2**(x+y))
        values = [p*q for p, q in product(a, b)]
        times = {value: t for t, value in enumerate(sorted(set(values)), 1)}
        witnesses.setdefault(tuple(times[z] for z in values), (a, b))

    results = {}
    for times in _flags():
        forward, backward = cycle_tests(trial_flag(times))
        witness = witnesses.get(times)
        if (forward == backward) != (witness is not None):
            raise AssertionError(f"Unresolved or inconsistent flag: {times}")
        results[times] = witness
    return results


def main():
    for t in (2, 4, 8):
        example = tensor_filter((1, 4), (1, t))
        extra = example.metric.frame.state(example.metric.term - example.grid)
        print("t =", t, "ranks", example.metric.ranks, "extra arrows", sorted(extra.edges))
    flags = census()
    total = Counter(map(max, flags))
    realized = Counter(max(times) for times, pair in flags.items() if pair)
    print("Nonzero stages | Candidates | Realized | Excluded")
    for n in sorted(total):
        print(n, total[n], realized[n], total[n] - realized[n], sep=" | ")


if __name__ == "__main__":
    main()
