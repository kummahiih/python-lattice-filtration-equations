"""Immutable typed symbolic expressions for integral lattice maps.

These operators are independent of category-equations graph operators.
Composition reads left-to-right. Exact evaluation is cached per expression;
constructing ordinary compositions and sums does not multiply matrices.
"""
from dataclasses import dataclass
from functools import cached_property, reduce
from .transformations import Lattice, LatticeMap, map_sum
from .dual_examples import determinant


@dataclass(frozen=True)
class MapExpr:
    op: str
    args: tuple = ()
    leaf: LatticeMap | None = None
    label: str = ""
    lattice: Lattice | None = None

    def __post_init__(self):
        if (type(self.op) is not str or type(self.label) is not str
                or type(self.args) is not tuple or any(type(a) is not MapExpr for a in self.args)):
            raise ValueError("Expected ordinary symbolic operation and label metadata")
        if self.op=="atom":
            if self.args or type(self.leaf) is not LatticeMap or not self.label or self.lattice is not None:
                raise ValueError("Expected a named typed map")
            return
        if self.op=="id":
            if self.args or self.leaf is not None or self.label or type(self.lattice) is not Lattice:
                raise ValueError("Expected a typed identity")
            return
        if self.leaf is not None or self.label or self.lattice is not None:
            raise ValueError("Unexpected leaf metadata")
        if self.op=="then":
            if len(self.args)!=2 or self.args[0].target!=self.args[1].source:
                raise ValueError("Composition has incompatible types")
        elif self.op=="sum":
            if len(self.args)<2 or any((a.source,a.target)!=(self.args[0].source,self.args[0].target)
                                      for a in self.args):
                raise ValueError("Sum requires at least two parallel maps")
        elif self.op in ("dual","inverse"):
            if len(self.args)!=1:
                raise ValueError("Expected one operand")
            if self.op=="inverse" and not self.args[0].invertible:
                raise ValueError("No structural certificate of integral invertibility")
        else:
            raise ValueError("Unknown symbolic operation")

    @cached_property
    def source(self):
        if self.op=="atom":
            return self.leaf.source
        if self.op=="id":
            return self.lattice
        if self.op=="dual":
            return self.args[0].target.dual()
        if self.op=="inverse":
            return self.args[0].target
        return self.args[0].source

    @cached_property
    def target(self):
        if self.op=="atom":
            return self.leaf.target
        if self.op=="id":
            return self.lattice
        if self.op=="dual":
            return self.args[0].source.dual()
        if self.op=="inverse":
            return self.args[0].source
        return self.args[-1].target

    @cached_property
    def invertible(self):
        if self.op=="atom":
            return (self.source.rank==self.target.rank and
                    abs(determinant(self.leaf.matrix))==1)
        if self.op=="id":
            return True
        if self.op=="sum":
            return False  # conservative: not inferred from a sum
        return all(a.invertible for a in self.args)

    @cached_property
    def value(self):
        if self.op=="atom":
            return self.leaf
        if self.op=="id":
            return LatticeMap.identity(self.lattice)
        if self.op=="then":
            return self.args[0].value.then(self.args[1].value)
        if self.op=="sum":
            return map_sum(*(a.value for a in self.args))
        if self.op=="dual":
            return self.args[0].value.dual()
        return self.args[0].value.inverse()

    def then(self,other):
        return MapExpr("then",(self,other))

    def dual(self):
        return MapExpr("dual",(self,))

    def inverse(self):
        return MapExpr("inverse",(self,))

    def __add__(self,other):
        return MapExpr("sum",(self,other))

    def with_args(self,args):
        return MapExpr(self.op,tuple(args),self.leaf,self.label,self.lattice)

    def __str__(self):
        if self.op=="atom":
            return self.label
        if self.op=="id":
            return "id("+self.lattice.name+")"
        if self.op=="then":
            return "("+str(self.args[0])+" ; "+str(self.args[1])+")"
        if self.op=="sum":
            return "("+" + ".join(map(str,self.args))+")"
        return ("dual" if self.op=="dual" else "inv")+"("+str(self.args[0])+")"


def atom(label,mapping):
    return MapExpr("atom",leaf=mapping,label=label)


def identity(lattice):
    return MapExpr("id",lattice=lattice)


def linear_sum(*args):
    if not args:
        raise ValueError("Empty symbolic sum requires an explicit typed zero")
    return args[0] if len(args)==1 else MapExpr("sum",tuple(args))


def prove_equal(a,b):
    """Equality of typed maps, not equality of category equations."""
    return type(a) is MapExpr and type(b) is MapExpr and a.value==b.value


def structural_cost(expr,objective="compact"):
    """Positive additive tree cost, with a factored-composition objective.

    Compact counts operation/leaf occurrences; n-ary sums count n-1.
    Factored doubles the cost of each composition to favor sharing a
    common factor. Neither objective claims to quantify human readability.
    """
    if objective not in ("compact","factored"):
        raise ValueError("Unknown extraction objective")
    if expr.op=="sum":
        local=len(expr.args)-1
    elif expr.op=="then" and objective=="factored":
        local=2
    else:
        local=1
    return local+sum(structural_cost(a,objective) for a in expr.args)
