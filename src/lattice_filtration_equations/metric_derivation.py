"""Checked symbolic pullback expansion with human-readable cross terms."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from .advanced_examples import matmul,transpose
from .symbolic_maps import linear_sum


def add_matrices(*matrices):
    a=matrices[0]
    return tuple(tuple(sum(m[i][j] for m in matrices)
                       for j in range(len(row))) for i,row in enumerate(a))


def pairing(f,g):
    return matmul(transpose(f.value.matrix),matmul(f.target.gram,g.value.matrix))


@dataclass(frozen=True)
class MetricTerm:
    left: object
    right: object
    matrix: tuple
    cross_term: bool = False

    def verify(self):
        expected=pairing(self.left,self.right)
        if self.cross_term:
            expected=add_matrices(expected,pairing(self.right,self.left))
        return self.matrix==expected

    def __str__(self):
        a,b=map(str,(self.left,self.right))
        first="("+a+")^T G ("+b+")"
        return first if not self.cross_term else first+" + ("+b+")^T G ("+a+")"


@dataclass(frozen=True)
class PullbackExpansion:
    expression: object
    components: tuple
    diagonal: tuple
    cross: tuple
    result: tuple

    def verify(self):
        expected_pairs=tuple((a,b) for a,b in combinations(self.components,2))
        # Equal repeated operands still contribute two off-diagonal terms.
        return (self.expression==linear_sum(*self.components)
                and tuple((t.left,t.right) for t in self.diagonal)==tuple((a,a) for a in self.components)
                and tuple((t.left,t.right) for t in self.cross)==expected_pairs
                and all(not t.cross_term for t in self.diagonal)
                and all(t.cross_term for t in self.cross)
                and all(t.verify() for t in self.diagonal+self.cross)
                and add_matrices(*(t.matrix for t in self.diagonal+self.cross))==self.result
                and self.expression.value.pullback()==self.result)

    def multiples_of(self,reference):
        """Return exact scalar coefficients of a specified nonzero metric."""
        ref=tuple(tuple(F(x) for x in row) for row in reference)
        if len(ref)!=len(self.result) or any(len(a)!=len(b) for a,b in zip(ref,self.result)):
            raise ValueError("Incompatible reference shape")
        pivot=next(((i,j) for i,row in enumerate(ref) for j,x in enumerate(row) if x),None)
        if pivot is None:
            raise ValueError("Zero reference")
        i,j=pivot
        def coefficient(m):
            c=m[i][j]/ref[i][j]
            if m!=tuple(tuple(c*x for x in row) for row in ref):
                raise ValueError("Metric contribution is not a scalar multiple")
            return c
        return (tuple(coefficient(t.matrix) for t in self.diagonal),
                tuple(coefficient(t.matrix) for t in self.cross),coefficient(self.result))


def expand_pullback(expression):
    def flatten(t):
        return tuple(v for a in t.args for v in flatten(a)) if t.op=="sum" else (t,)
    components=flatten(expression)
    normalized=linear_sum(*components)
    if normalized.value!=expression.value:
        raise AssertionError("Sum normalization changed the map")
    diagonal=tuple(MetricTerm(a,a,pairing(a,a)) for a in components)
    cross=tuple(MetricTerm(a,b,add_matrices(pairing(a,b),pairing(b,a)),True)
                for a,b in combinations(components,2))
    result=PullbackExpansion(normalized,components,diagonal,cross,expression.value.pullback())
    if not result.verify():
        raise AssertionError("Invalid pullback expansion")
    return result
