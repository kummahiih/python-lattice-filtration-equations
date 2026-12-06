"""CXXXV: finite arithmetic compatibility inside certified ordered kernels."""
from dataclasses import dataclass
from fractions import Fraction as F

from .arithmetic_deformation import _kernel
from .arithmetic_filtration import ArithmeticFiltration, worked_example as arithmetic_example
from .dual_examples import determinant, inverse
from .guarded_composition import compose_guarded
from .level_geometry import LevelStructure
from .ordered_kernel import OrderedKernelCertificate, certify_ordered_kernel, worked_example as ordered_example
from .rational_product_formula import ProductFormulaCertificate, product_formula
from .denominator_clearing import LocalCorrectionCertificate
from .slope_admissibility import certify_injection
from .transformations import LatticeMap, identity_matrix, matmul


def _native(a):
    if any(F(x).denominator != 1 for row in a for x in row):
        raise ArithmeticError("Expected an integral coefficient matrix")
    return tuple(tuple(int(x) for x in row) for row in a)


@dataclass(frozen=True)
class ArithmeticGuardStage:
    """Entire intersection of one compatibility kernel with the fixed stage."""

    conditions: tuple
    level: LevelStructure
    stage_inclusion: LatticeMap
    ambient_entry: LatticeMap
    arithmetic_lift: LatticeMap
    restricted: LatticeMap
    local_witnesses: tuple
    ledger: object

    @property
    def index(self):
        return self.level.order


def _data(guard, arithmetic, coordinate_map):
    if not isinstance(guard, OrderedKernelCertificate) or not guard.verify():
        raise ValueError("Expected a verified canonical ordered-kernel certificate")
    if not isinstance(arithmetic, ArithmeticFiltration) or not arithmetic.verify():
        raise ValueError("Expected a verified finite arithmetic filtration")
    j = guard.inclusion
    standard = arithmetic.stages[0].deformation.inclusion.target
    if (not isinstance(coordinate_map, LatticeMap)
            or coordinate_map.source != j.target
            or coordinate_map.target != standard
            or coordinate_map.source.rank != coordinate_map.target.rank
            or abs(determinant(coordinate_map.matrix)) != 1):
        raise ValueError("Expected a typed unimodular arithmetic coordinate map")
    # Arithmetic coordinates need not be isometric to the geometric chart.
    family = j.then(coordinate_map).matrix
    rank = j.source.rank
    composition = compose_guarded(guard)
    stages, steps = [], []
    for i, stage in enumerate(arithmetic.stages):
        d = stage.deformation
        pulled = tuple(sorted(set(
            (m, tuple(int(x) % m for x in matmul((row,), family)[0]))
            for m, row in d.conditions)))
        level = LevelStructure(j.source, _kernel(rank, pulled))
        h = level.kernel
        domain = level.kernel_lattice(name=f"AS{i}")
        inclusion = LatticeMap(domain, j.source, h)
        entry = inclusion.then(j)
        if not inclusion.is_isometric_embedding or not entry.is_isometric_embedding:
            raise ArithmeticError("Intersection metric mismatch")
        if (domain.det_squared != level.order**2*j.source.det_squared
                or d.index % level.order):
            raise ArithmeticError("Stage index or covolume ledger failed")
        if any(x % m for m, row in pulled for x in _native(matmul((row,), h))[0]):
            raise ArithmeticError("Pulled-back congruence failed")
        # A second path through the original arithmetic kernel proves membership.
        k = d.inclusion
        lift = LatticeMap(domain, k.source,
                          matmul(inverse(k.matrix), entry.then(coordinate_map).matrix))
        if lift.then(k) != entry.then(coordinate_map):
            raise ArithmeticError("Arithmetic and geometric coefficient routes disagree")
        ledger = product_formula(level.order)
        losses = dict(ledger.valuations)
        witnesses = []
        for p, names in d.schedule:
            checked = arithmetic.model.common_corrections(family, h, p, names)
            if any(not w.verify() or w.loss != losses.get(p, 0) for _, w in checked):
                raise ArithmeticError("Pulled-back local integrality or index loss failed")
            witnesses.append((p, checked))
        if not set(losses) <= {p for p, _ in d.schedule}:
            raise ArithmeticError("Unexpected prime in stage index")
        restricted = composition.restricted_map(entry)
        current = ArithmeticGuardStage(pulled, level, inclusion, entry, lift,
                                       restricted, tuple(witnesses), ledger)
        if stages:
            previous = stages[-1]
            step = LatticeMap(domain, previous.stage_inclusion.source,
                              matmul(inverse(previous.level.kernel), h))
            if (not step.is_isometric_embedding
                    or step.then(previous.stage_inclusion) != inclusion
                    or step.then(previous.restricted) != restricted
                    or abs(determinant(step.matrix))*previous.index != current.index):
                raise ArithmeticError("Restricted compatibility chain failed")
            steps.append(step)
        stages.append(current)
    return tuple(stages), tuple(steps)


@dataclass(frozen=True)
class ArithmeticGuardCertificate:
    guard: OrderedKernelCertificate
    arithmetic: ArithmeticFiltration
    coordinate_map: LatticeMap
    stages: tuple[ArithmeticGuardStage, ...]
    steps: tuple[LatticeMap, ...]

    @property
    def indices(self):
        return tuple(s.index for s in self.stages)

    @property
    def step_indices(self):
        return tuple(int(abs(determinant(s.matrix))) for s in self.steps)

    def verify(self):
        try:
            if type(self.stages) is not tuple or type(self.steps) is not tuple:
                return False
            for stage in self.stages:
                if (type(stage) is not ArithmeticGuardStage
                        or type(stage.conditions) is not tuple
                        or type(stage.ledger) is not ProductFormulaCertificate
                        or not stage.ledger.verify()
                        or type(stage.local_witnesses) is not tuple):
                    return False
                for m, row in stage.conditions:
                    if (type(m) is not int or type(row) is not tuple
                            or any(type(x) is not int for x in row)):
                        return False
                for p, checked in stage.local_witnesses:
                    if type(p) is not int or type(checked) is not tuple:
                        return False
                    if any(type(w) is not LocalCorrectionCertificate or not w.verify()
                           for _, w in checked):
                        return False
            return _data(self.guard, self.arithmetic, self.coordinate_map) == (
                self.stages, self.steps)
        except (ValueError, TypeError, AttributeError, IndexError, ArithmeticError,
                NotImplementedError):
            return False

    def restricted_expressions(self):
        if not self.verify():
            raise ValueError("Invalid arithmetic guard certificate")
        return compose_guarded(self.guard).restricted_expressions(self.stages[-1].ambient_entry)

    def norm_certificate(self, norm_squared_bound, *, minimum_index=1):
        """Apply CXXXIV only to the actual injective final restricted map."""
        if not self.verify():
            raise ValueError("Invalid arithmetic guard certificate")
        return certify_injection(self.stages[-1].restricted, norm_squared_bound,
                                 minimum_index=minimum_index)


def intersect_arithmetic_guard(guard, arithmetic, coordinate_map):
    """Pull the entire finite compatibility chain back into a canonical guard.

    The explicit coordinate map identifies integer coefficient charts,
    not necessarily Euclidean metrics. The underlying finite twist API
    supports ranks one and two; the proper canonical guard here has rank one.
    """
    return ArithmeticGuardCertificate(guard, arithmetic, coordinate_map,
                                      *_data(guard, arithmetic, coordinate_map))


def worked_example():
    c = ordered_example()
    guard = certify_ordered_kernel(((1, F(1, 2)), (0, 1)), c.replacement, c.later)
    arithmetic = arithmetic_example()
    chart = LatticeMap(guard.inclusion.target,
                       arithmetic.stages[0].deformation.inclusion.target,
                       identity_matrix(2))
    return intersect_arithmetic_guard(guard, arithmetic, chart)


def main():
    from .symbolic_maps import prove_equal
    c = worked_example()
    print("Ambient arithmetic indices:", c.arithmetic.indices)
    print("Guard intersection indices:", c.indices)
    print("Restricted map:", c.stages[-1].restricted.matrix)
    print("Image index:", c.norm_certificate(1, minimum_index=10).saturation_index)
    a, b = c.restricted_expressions()
    print("Certified symbolic equality:", prove_equal(a, b))


if __name__ == "__main__":
    main()
