"""CXXI: ordered full-rank compatibility chains of finite rational twists."""
from dataclasses import dataclass
from math import prod

from .advanced_examples import matmul
from .arithmetic_deformation import arithmetic_deformation, shear_example
from .arithmetic_rotation import arithmetic_rotation
from .degree_laws import index_identity
from .dual_examples import inverse
from .filtration import canonical_filtration
from .level_geometry import LevelStructure
from .rational_product_formula import product_formula
from .rational_twists import FiniteRationalTwists
from .transformations import LatticeMap, TransformationDiagram


@dataclass(frozen=True)
class CompatibilityStage:
    deformation: object
    lattice: object
    canonical: tuple

    @property
    def level(self):
        return self.deformation.level

    @property
    def index(self):
        return self.level.order

    @property
    def slope_profile(self):
        """Exact (rank, squared quotient covolume) pairs; no rounded logs."""
        return tuple((s.quotient_rank, s.quotient_det_squared)
                     for s in self.canonical[1:])


@dataclass(frozen=True)
class CompatibilityStep:
    inclusion: LatticeMap
    quotient: LevelStructure
    ledger: object

    @property
    def index(self):
        return self.quotient.order


def _stage(model, schedule, i):
    d = arithmetic_deformation(model, schedule)
    lattice = d.level.kernel_lattice(name=f"K{i}")
    # The physical metric is the standard integral coordinate metric.
    gram = tuple(tuple(int(x) for x in row) for row in lattice.gram)
    if gram != lattice.gram:
        raise ArithmeticError("Expected integral kernel metric")
    return CompatibilityStage(d, lattice, canonical_filtration(gram))


def _data(model, constraints):
    if type(model) is not FiniteRationalTwists:
        raise ValueError("Expected a finite rational twist model")
    constraints = tuple(tuple(c) for c in constraints)
    schedule = {}
    stages = [_stage(model, (), 0)]
    steps = []
    for i, (p, name) in enumerate(constraints, 1):
        # Validate even redundant constraints; I is always allowed.
        model._allowed(p, ("I",) if name == "I" else ("I", name))
        names = schedule.setdefault(p, {"I"})
        names.add(name)
        stage = _stage(model, tuple((q, tuple(sorted(v))) for q,v in
                                   sorted(schedule.items())), i)
        previous = stages[-1]
        a = matmul(inverse(previous.level.kernel), stage.level.kernel)
        inclusion = LatticeMap(stage.lattice, previous.lattice, a)
        if not inclusion.is_isometric_embedding:
            raise ArithmeticError("Stage inclusion is not isometric")
        native = tuple(tuple(int(x) for x in row) for row in inclusion.matrix)
        quotient = LevelStructure(previous.lattice, native)
        idx, image, target = index_identity(inclusion)
        if (idx != quotient.order or idx*previous.index != stage.index
                or image != stage.lattice.det_squared
                or image != idx**2*target):
            raise ArithmeticError("Stage index or covolume identity failed")
        steps.append(CompatibilityStep(inclusion, quotient, product_formula(idx)))
        stages.append(stage)
    if prod(s.index for s in steps) != stages[-1].index:
        raise ArithmeticError("Index chain does not telescope")
    if steps:
        composed = steps[-1].inclusion
        for step in reversed(steps[:-1]):
            composed = composed.then(step.inclusion)
        if composed.matrix != stages[-1].level.kernel:
            raise ArithmeticError("Composite differs from ambient inclusion")
    return constraints, tuple(stages), tuple(steps)


@dataclass(frozen=True)
class ArithmeticFiltration:
    model: FiniteRationalTwists
    constraints: tuple
    stages: tuple[CompatibilityStage, ...]
    steps: tuple[CompatibilityStep, ...]

    @property
    def indices(self):
        return tuple(s.index for s in self.stages)

    @property
    def step_indices(self):
        return tuple(s.index for s in self.steps)

    def label_projection(self, fine, coarse, coordinates):
        """Reduce an ambient quotient label from stage fine to stage coarse."""
        if (type(fine) is not int or type(coarse) is not int
                or not 0 <= coarse <= fine < len(self.stages)):
            raise ValueError("Expected ordered stage numbers")
        x = self.stages[fine].level.label(coordinates)
        return self.stages[coarse].level.label(x)

    def diagram(self):
        """Typed inclusion chain, directed from smallest to largest lattice."""
        if not self.steps:
            raise ValueError("No edges in an empty constraint chain")
        d = TransformationDiagram(s.inclusion for s in self.steps)
        labels = tuple(s.lattice.name for s in reversed(self.stages))
        term = d.C(labels[0])
        for name in labels[1:]:
            term = term*d.C(name)
        if (not d.check_term(term) or
                {(e.source, e.sink) for e in term.operations} != set(d.maps)
                or d.path(*labels).matrix != self.stages[-1].level.kernel):
            raise ArithmeticError("Inclusion diagram failed")
        return d, term

    def verify(self):
        try:
            expected = _data(self.model, self.constraints)
            if (self.constraints, self.stages, self.steps) != expected:
                return False
            if not all(s.deformation.verify() for s in self.stages):
                return False
            if not all(s.ledger.verify() for s in self.steps):
                return False
            if self.steps:
                self.diagram()
            return True
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def arithmetic_filtration(model, constraints):
    """Add one (prime, twist name) at a time; retain redundant stages."""
    return ArithmeticFiltration(model, *_data(model, constraints))


def worked_example():
    r = arithmetic_rotation()
    model = FiniteRationalTwists(shear_example().twists + (r.model.twists[1],))
    return arithmetic_filtration(model, ((2, "X"), (2, "Y"), (5, "T")))


def main():
    c = worked_example()
    for stage in c.stages:
        print(stage.lattice.name, "kernel", stage.level.kernel,
              "index", stage.index, "canonical", stage.slope_profile)
    print("relative indices:", c.step_indices, "verified:", c.verify())


if __name__ == "__main__":
    main()
