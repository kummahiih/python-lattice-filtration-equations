"""CXLV: finite congruence compatibility inside saturated agreement domains.

Congruences are explicit integral rows modulo positive integers. The
dual-HNF constructor is checked by a separate lifted homogeneous kernel.
"""
from dataclasses import dataclass
from math import lcm

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from .arithmetic_deformation import _kernel
from .dual_examples import determinant, inverse, rational_filtration
from .guarded_composition import _replacement
from .level_geometry import LevelStructure
from .rational_product_formula import MAX_COMPONENT, ProductFormulaCertificate, product_formula
from .saturated_agreement import IntegralKernel, SaturatedAgreementDomain, integral_kernel
from .transformations import LatticeMap, matmul, transpose

MAX_RANK = 8
MAX_ROWS = 12


def _conditions(conditions,n):
    if not 1 <= n <= MAX_RANK:
        raise ValueError("Compatibility rank exceeds bounded scope")
    conditions = tuple((m,tuple(row)) for m,row in conditions)
    if len(conditions) > MAX_ROWS:
        raise ValueError("Too many compatibility rows")
    if any(type(m) is not int or not 2 <= m <= MAX_COMPONENT
           or len(row) != n or any(type(x) is not int for x in row)
           for m,row in conditions):
        raise ValueError("Expected integer congruence rows with bounded moduli")
    if lcm(*(m for m,_ in conditions)) > MAX_COMPONENT:
        raise ValueError("Common modulus exceeds CX bound")
    return tuple(sorted(set((m,tuple(x % m for x in row))
                            for m,row in conditions)))


def _lift_rows(conditions):
    return tuple(row+tuple(-m if i==j else 0 for j in range(len(conditions)))
                 for i,(m,row) in enumerate(conditions))


def _pull(conditions,entry):
    return _conditions(((m,tuple(int(x) % m for x in matmul((row,),entry.matrix)[0]))
                        for m,row in conditions),entry.source.rank)


def _integral(matrix):
    return all(x.denominator == 1 for row in matrix for x in row)


@dataclass(frozen=True)
class CongruenceKernel:
    conditions: tuple
    level: LevelStructure
    lifted: IntegralKernel
    ledger: ProductFormulaCertificate

    @property
    def index(self):
        return self.level.order

    def verify(self):
        try:
            if (type(self.level) is not LevelStructure
                    or type(self.conditions) is not tuple
                    or any(type(c) is not tuple or len(c)!=2 or type(c[1]) is not tuple
                           for c in self.conditions)
                    or type(self.lifted) is not IntegralKernel or not self.lifted.verify()
                    or type(self.ledger) is not ProductFormulaCertificate
                    or not self.ledger.verify() or self.ledger.value != self.index):
                return False
            n = self.level.rank
            if (self.conditions != _conditions(self.conditions,n)
                    or self.lifted.rows != _lift_rows(self.conditions)
                    or self.lifted.ambient_rank != n+len(self.conditions)
                    or self.lifted.rank != n):
                return False
            # The projection of the lifted kernel is bijective onto the
            # congruence lattice: each nonzero modulus fixes its slack.
            p = self.lifted.columns[:n]
            h = self.level.kernel
            if abs(determinant(p)) != self.index:
                return False
            # Two integral change-of-basis checks, independent of dual HNF.
            if not (_integral(matmul(inverse(p),h))
                    and _integral(matmul(inverse(h),p))):
                return False
            return all(sum(a*b for a,b in zip(row,col)) % m == 0
                       for m,row in self.conditions for col in transpose(h))
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError):
            return False


def congruence_kernel(lattice,conditions):
    """Complete finite-index compatibility kernel with a separate witness."""
    conditions = _conditions(conditions,lattice.rank)
    level = LevelStructure(lattice,_kernel(lattice.rank,conditions))
    lifted = integral_kernel(_lift_rows(conditions),lattice.rank+len(conditions))
    result = CongruenceKernel(conditions,level,lifted,product_formula(level.order))
    if not result.verify():
        raise ArithmeticError("Independent congruence kernel certificate failed")
    return result


def _saturated(entry):
    if type(entry) is not LatticeMap or not entry.is_isometric_embedding:
        return False
    s = smith_normal_form(Matrix([[int(x) for x in row] for row in entry.matrix]),
                          domain=ZZ)
    return all(abs(s[i,i]) == 1 for i in range(entry.source.rank))


def _data(domain,conditions,entry):
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or not domain.rank):
        raise ValueError("Expected a positive verified agreement domain")
    j,c = domain.inclusion,domain.composition
    if (not _saturated(entry) or entry.target != j.source):
        raise ValueError("Expected saturated isometric inclusion into the kernel chart")
    a = congruence_kernel(j.target,conditions)
    k = congruence_kernel(j.source,_pull(a.conditions,j))
    w = congruence_kernel(entry.source,_pull(k.conditions,entry))
    if a.index % k.index or k.index % w.index:
        raise ArithmeticError("Quotient injection index divisibility failed")
    used = {j.source.name,j.target.name,c.replacement.target.name,entry.source.name}
    for step in c.steps:
        e = _replacement(step)
        used.update((e.source.name,e.target.name))
    def inclusion(cert,name):
        while name in used:
            name = "_" + name
        used.add(name)
        return LatticeMap(cert.level.kernel_lattice(name=name),cert.level.lattice,
                          cert.level.kernel)
    h = inclusion(k,"AK")
    t = inclusion(w,"AW")
    if any(not m.is_isometric_embedding or m.source.det_squared !=
           cert.index**2*m.target.det_squared for m,cert in ((h,k),(t,w))):
        raise ArithmeticError("Compatibility volume identity failed")
    stage = t.then(entry)
    ambient = h.then(j)
    lift = LatticeMap(t.source,h.source,matmul(inverse(h.matrix),stage.matrix))
    ambient_lift = matmul(inverse(a.level.kernel),ambient.matrix)
    if (not _integral(ambient_lift) or not lift.is_isometric_embedding
            or lift.then(h) != stage or lift.then(ambient) != stage.then(j)):
        raise ArithmeticError("Arithmetic intersection diagram failed")
    full_map = c.restricted_map(ambient)
    stage_map = c.restricted_map(stage.then(j))
    if lift.then(full_map) != stage_map:
        raise ArithmeticError("Restricted transformations disagree")
    return a,k,w,h,t,lift,full_map,stage_map


@dataclass(frozen=True)
class ArithmeticAgreement:
    domain: SaturatedAgreementDomain
    conditions: tuple
    entry: LatticeMap
    ambient: CongruenceKernel
    kernel: CongruenceKernel
    stage: CongruenceKernel
    kernel_inclusion: LatticeMap
    stage_inclusion: LatticeMap
    stage_into_kernel: LatticeMap
    restricted_kernel: LatticeMap
    restricted_stage: LatticeMap

    @property
    def indices(self):
        return self.ambient.index,self.kernel.index,self.stage.index

    def verify(self):
        try:
            if (type(self.conditions) is not tuple
                    or any(type(row) is not tuple or len(row)!=2
                           or type(row[1]) is not tuple for row in self.conditions)
                    or any(type(k) is not CongruenceKernel or not k.verify()
                           for k in (self.ambient,self.kernel,self.stage))
                    or any(type(m) is not LatticeMap for m in
                           (self.entry,self.kernel_inclusion,self.stage_inclusion,
                            self.stage_into_kernel,self.restricted_kernel,self.restricted_stage))):
                return False
            if self.conditions != self.ambient.conditions:
                return False
            return _data(self.domain,self.conditions,self.entry) == (
                self.ambient,self.kernel,self.stage,self.kernel_inclusion,
                self.stage_inclusion,self.stage_into_kernel,
                self.restricted_kernel,self.restricted_stage)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False

    def label_image(self,coordinates):
        """Map a stage quotient label to the kernel and ambient quotients."""
        if not self.verify():
            raise ValueError("Invalid arithmetic agreement certificate")
        x = self.stage.level.label(coordinates)
        y = tuple(int(sum(a*b for a,b in zip(row,x))) for row in self.entry.matrix)
        j = self.domain.inclusion
        z = tuple(int(sum(a*b for a,b in zip(row,y))) for row in j.matrix)
        return self.kernel.level.label(y),self.ambient.level.label(z)

    def canonical_after(self):
        """Recompute, not inherit, the canonical flag in the new metric."""
        if not self.verify():
            raise ValueError("Invalid arithmetic agreement certificate")
        return rational_filtration(self.kernel_inclusion.source.gram)


def arithmetic_agreement(domain,conditions,*,entry=None):
    """Intersect ambient congruences with K and a supplied saturated stage.

    Entry defaults to the full kernel. The coefficient chart is explicit:
    congruence rows act on the original ambient chart, not on physical
    Cartesian coordinates. No general twisted-lattice model is claimed.
    """
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or not domain.rank):
        raise ValueError("Expected positive verified agreement domain")
    if entry is None:
        entry = LatticeMap.identity(domain.inclusion.source)
    conditions = _conditions(conditions,domain.inclusion.target.rank)
    return ArithmeticAgreement(domain,conditions,entry,*_data(domain,conditions,entry))


def worked_example():
    from .agreement_minima import tilted_example, agreement_minima
    m = agreement_minima(tilted_example())
    return arithmetic_agreement(m.flag.domain,((2,(1,0,0)),),
                                entry=m.stages[0].inclusion)


def main():
    from .euclidean_minima import successive_minima
    from .symbolic_maps import prove_equal
    from .transformations import TransformationDiagram
    c = worked_example()
    assert c.verify()
    print("Ambient, kernel, stage indices:",c.indices)
    print("Compatible kernel determinant squared:",c.kernel_inclusion.source.det_squared)
    print("Canonical ranks after:",tuple(s.rank for s in c.canonical_after()))
    print("Squared minima after:",successive_minima(c.kernel_inclusion.source).squared_minima)
    entry = c.stage_inclusion.then(c.entry).then(c.domain.inclusion)
    composition = c.domain.composition
    assert prove_equal(*composition.restricted_expressions(entry))
    diagram = TransformationDiagram((entry,composition.replacement,c.restricted_stage))
    C,I = diagram.C,diagram.I
    a,b,t = entry.source.name,entry.target.name,c.restricted_stage.target.name
    assert diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                  C(a)*(C(b)+I)*C(t))


if __name__ == "__main__":
    main()
