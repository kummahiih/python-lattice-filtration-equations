"""Small exact Euclidean lattice filtrations, with category-equation output."""
from .filtration import Stage, canonical_filtration
from .equations import filtration_equations

from .embedding import GraphEmbedding, embed_equation
from .lazy_lattice import lazy_lattice, lazy_pair_lattice, LazyIncidenceLattice, LazyMetric, LazyQuotient
from .candidates import FactorCandidate, lattice_candidates, intersection_candidates

from .egraph import EGraph, NodeBudgetExceeded, RewriteWitness, expression_cost
from .saturation import SaturationResult, saturate
from .semantics import context_key, context_equal

__all__ = ["Stage", "canonical_filtration", "filtration_equations",
           "GraphEmbedding", "embed_equation", "lazy_lattice", "lazy_pair_lattice",
           "LazyIncidenceLattice", "LazyMetric", "LazyQuotient", "FactorCandidate",
           "lattice_candidates", "intersection_candidates", "EGraph", "NodeBudgetExceeded",
           "RewriteWitness", "expression_cost", "SaturationResult", "saturate",
           "context_key", "context_equal"]

from .geometry import Vector, geometric_from_operator, t, s, generator_vectors, generator_gram, geometric_lattice, GeometricLattice
from .geometric_analysis import GEOMETRIC_RULES, simplify_geometry

__all__ += ["Vector", "geometric_from_operator", "t", "s", "generator_vectors",
            "generator_gram", "geometric_lattice", "GeometricLattice",
            "GEOMETRIC_RULES", "simplify_geometry"]
