"""Exact spans of finite actions of elementary abelian two-groups."""

from dataclasses import dataclass
from fractions import Fraction

from .weighted_kernels import MeasuredSet, WeightedKernel


def _index(value, size):
    return type(value) is int and 0 <= value < size


@dataclass(frozen=True)
class BinaryAction:
    """Ordered objects and the commuting involutions acting on their indices.

    Each generator contributes a distinct binary group coordinate, even when
    it acts trivially. The empty generator list gives the trivial group.
    """

    name: str
    labels: tuple
    generators: tuple = ()

    def __post_init__(self):
        if type(self.name) is not str or not self.name or isinstance(self.labels, str):
            raise ValueError("Expected a name and a sequence of object labels")
        labels = tuple(self.labels)
        if any(type(s) is not str or not s for s in labels) or len(set(labels)) != len(labels):
            raise ValueError("Object labels must be distinct nonempty strings")
        perms = tuple(tuple(p) for p in self.generators)
        n = len(labels)
        for j, p in enumerate(perms):
            if (len(p) != n or any(not _index(i, n) for i in p)
                    or any(p[p[i]] != i for i in range(n))):
                raise ValueError("Generator must be an involution on the object indices")
            if any(p[q[i]] != q[p[i]] for q in perms[:j] for i in range(n)):
                raise ValueError("Generators must commute")
        object.__setattr__(self, "labels", labels)
        object.__setattr__(self, "generators", perms)

    @property
    def order(self):
        return 1 << len(self.generators)

    def move(self, mask, point):
        if not _index(mask, self.order) or not _index(point, len(self.labels)):
            raise ValueError("Group element or object index out of range")
        for j, perm in enumerate(self.generators):
            if mask & (1 << j):
                point = perm[point]
        return point

    def orbits(self):
        """Orbit tuples in order of least object index."""
        seen = set()
        parts = []
        for i in range(len(self.labels)):
            if i in seen:
                continue
            orbit = {i}
            for p in self.generators:
                orbit.update([p[x] for x in orbit])
            seen.update(orbit)
            parts.append(tuple(sorted(orbit)))
        return tuple(parts)

    def _coordinates(self):
        parts = self.orbits()
        chart = MeasuredSet(self.name, tuple(self.labels[o[0]] for o in parts),
                            tuple(self.order // len(o) for o in parts))
        return chart, {i: k for k, orbit in enumerate(parts) for i in orbit}


@dataclass(frozen=True)
class ActionMap:
    """An object map equivariant for a homomorphism specified on generators."""

    source: BinaryAction
    target: BinaryAction
    objects: tuple
    images: tuple

    def __post_init__(self):
        if type(self.source) is not BinaryAction or type(self.target) is not BinaryAction:
            raise ValueError("Expected action groupoid endpoints")
        objs, images = tuple(self.objects), tuple(self.images)
        if (len(objs) != len(self.source.labels)
                or any(not _index(t, len(self.target.labels)) for t in objs)):
            raise ValueError("Invalid object map")
        if (len(images) != len(self.source.generators)
                or any(not _index(h, self.target.order) for h in images)):
            raise ValueError("Invalid generator images")
        for p, h in zip(self.source.generators, images):
            if any(objs[p[i]] != self.target.move(h, t) for i, t in enumerate(objs)):
                raise ValueError("Object map is not equivariant")
        object.__setattr__(self, "objects", objs)
        object.__setattr__(self, "images", images)

    @classmethod
    def identity(cls, groupoid):
        return cls(groupoid, groupoid, tuple(range(len(groupoid.labels))),
                   tuple(1 << i for i in range(len(groupoid.generators))))


@dataclass(frozen=True)
class ActionSpan:
    left: ActionMap
    right: ActionMap

    def __post_init__(self):
        if (type(self.left) is not ActionMap or type(self.right) is not ActionMap
                or self.left.source != self.right.source):
            raise ValueError("Span legs must share an apex")
        if not self.left.target.labels or not self.right.target.labels:
            raise ValueError("Operator endpoints must be nonempty")

    def reversed(self):
        """Exchange the legs; evaluation gives the measured adjoint."""
        return ActionSpan(self.right, self.left)

    def kernel(self):
        """BHW full-inverse-image coordinates; source mass is |Aut(x)|."""
        x, xcoord = self.left.target._coordinates()
        y, ycoord = self.right.target._coordinates()
        entries = [[Fraction(0) for _ in x.labels] for _ in y.labels]
        apex = self.left.source
        for orbit in apex.orbits():
            s = orbit[0]
            entries[ycoord[self.right.objects[s]]][xcoord[self.left.objects[s]]] += Fraction(
                len(orbit), apex.order)
        return WeightedKernel(x, y, entries)

    def then(self, other, *, max_candidates=100_000):
        """Compose by constructing the weak pullback and its two outer legs.

        The budget bounds the number of candidate (s, middle arrow, t) triples.
        """
        if type(other) is not ActionSpan or self.right.target != other.left.target:
            raise ValueError("The middle action groupoids must agree")
        s_apex, middle, t_apex = self.left.source, self.right.target, other.left.source
        candidates = len(s_apex.labels) * middle.order * len(t_apex.labels)
        if type(max_candidates) is not int or max_candidates < 0 or candidates > max_candidates:
            raise ValueError("Weak pullback exceeds candidate budget")

        triples = []
        if candidates:
            for s, start in enumerate(self.right.objects):
                for h in range(middle.order):
                    end = middle.move(h, start)
                    triples.extend((s, h, t) for t, target in enumerate(other.left.objects)
                                   if target == end)
        index = {v: i for i, v in enumerate(triples)}
        perms = []
        for p, image in zip(s_apex.generators, self.right.images):
            perms.append(tuple(index[p[s], h ^ image, t] for s, h, t in triples))
        for p, image in zip(t_apex.generators, other.left.images):
            perms.append(tuple(index[s, image ^ h, p[t]] for s, h, t in triples))
        apex = BinaryAction("weak pullback", tuple(f"{s},{h},{t}" for s, h, t in triples), perms)
        left = ActionMap(apex, self.left.target, tuple(self.left.objects[s] for s, _, _ in triples),
                         self.left.images + (0,) * len(t_apex.generators))
        right = ActionMap(apex, other.right.target, tuple(other.right.objects[t] for _, _, t in triples),
                          (0,) * len(s_apex.generators) + other.right.images)
        return ActionSpan(left, right)


def mixed_middle():
    coords = BinaryAction("ends", ("fixed orbit", "free orbit"))
    middle = BinaryAction("middle", ("fixed", "left", "right"), ((0, 2, 1),))
    outer = ActionMap.identity(coords)
    return (ActionSpan(outer, ActionMap(coords, middle, (0, 1), ())),
            ActionSpan(ActionMap(coords, middle, (0, 2), ()), outer))


def main():
    first, second = mixed_middle()
    composite = first.then(second)
    print("weak pullback objects:", composite.left.source.labels)
    print("composite operator:", composite.kernel().operator)
    print("agrees with weighted composition:", composite.kernel() == first.kernel().then(second.kernel()))


if __name__ == "__main__":
    main()
