"""Small exact Euclidean lattice filtrations, with category-equation output."""
from .filtration import Stage, canonical_filtration
from .persistence import PersistenceBoundary, StagePersistence, stage_persistence
from .probability_bounds import PersistenceProbabilityBounds, persistence_probability_bounds
from .equations import filtration_equations

from .embedding import GraphEmbedding, embed_equation
from .lazy_lattice import lazy_lattice, lazy_pair_lattice, LazyIncidenceLattice, LazyMetric, LazyQuotient
from .candidates import FactorCandidate, lattice_candidates, intersection_candidates

from .egraph import EGraph, NodeBudgetExceeded, RewriteWitness, expression_cost
from .saturation import SaturationResult, saturate
from .semantics import context_key, context_equal

__all__ = ["Stage", "canonical_filtration", "filtration_equations",
           "PersistenceBoundary", "StagePersistence", "stage_persistence",
           "PersistenceProbabilityBounds", "persistence_probability_bounds",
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

from .geometry import Site, generator_labels, d, f, l
from .crystal import PeriodicCrystal, p
from .geometric_analysis import CRYSTAL_RULES

__all__ += ["Site", "generator_labels", "d", "f", "l", "PeriodicCrystal", "p",
            "CRYSTAL_RULES"]

# Loading the filtration implementation also imports several runnable example
# modules. Defer these exports until requested, so python -m examples does
# not execute a module that was already imported by package initialization.
_CRYSTAL_FILTRATION_EXPORTS = (
    "GramFiltration", "PeriodFiltration", "canonical_small_filtration",
    "canonical_period_filtration", "canonical_crystal_filtration", "crystal_stage",
)
__all__ += list(_CRYSTAL_FILTRATION_EXPORTS)


_BASIS_EXPORTS = ("BasisCertificate", "basis_from_full_rank", "gram_schmidt_squared")
__all__ += list(_BASIS_EXPORTS)


_ORTHOGONAL_EXPORTS = ("OrthogonalSplit", "OrthogonalSum", "orthogonal_split",
                       "orthogonal_components", "coordinate_blocks", "orthogonal_sum")
__all__ += list(_ORTHOGONAL_EXPORTS)


_TENSOR_EXPORTS = ("TensorProduct", "tensor_product", "tensor_power",
                   "BarnesWall", "barnes_wall_lattice")
__all__ += list(_TENSOR_EXPORTS)


_LEVEL_EXPORTS = ("LevelStructure", "LevelAction")
__all__ += list(_LEVEL_EXPORTS)


_EXTERIOR_EXPORTS = ("ExteriorPower", "exterior_map", "filtration_volumes")
__all__ += list(_EXTERIOR_EXPORTS)


_RECIPROCAL_EXPORTS = ("PeriodGeometry", "GaussianDensityBounds", "gaussian_density_bounds",
                       "crystal_position_density_squared")
__all__ += list(_RECIPROCAL_EXPORTS)


_PARTITION_EXPORTS = ("Partition", "DominanceCertificate", "dominated_by", "dominance_certificate",
                      "paired_shape", "paired_loss", "reduced_gap", "rectangle_partitions",
                      "degree_polygon_concave")
__all__ += list(_PARTITION_EXPORTS)


_CERTIFICATE_EXPORTS = ("IntegralFormWitness", "VerifiedForm", "PolygonCertificate",
                        "form_order", "degree_compare", "verify_integral_form", "certify_polygon")
__all__ += list(_CERTIFICATE_EXPORTS)


_CERTIFIED_GEOMETRY_EXPORTS = ("GeometryWitness", "LevelTransport", "CertifiedRewrite",
                               "transport_geometry", "simplify_certified_isometry")
__all__ += list(_CERTIFIED_GEOMETRY_EXPORTS)


_FACTORED_CERTIFICATE_EXPORTS = ("FactoredForm", "certify_factored_polygon")
__all__ += list(_FACTORED_CERTIFICATE_EXPORTS)


_DERIVED_CERTIFICATE_EXPORTS = ("PolygonProof", "PolygonState", "RankBound", "SubquotientGeometry", "subquotient_geometry")
__all__ += list(_DERIVED_CERTIFICATE_EXPORTS)


_CERTIFIED_GRAPH_EXPORTS = ("TypedGraphFrame", "GraphLedger", "BoundaryMap", "PolygonObligation",
                            "CertifiedGraphRewrite", "graph_ledger", "simplify_certified_graph")
__all__ += list(_CERTIFIED_GRAPH_EXPORTS)


_EUCLIDEAN_MINIMA_EXPORTS = ("MinimaCertificate", "ClosestPointCertificate", "MetricBoundCertificate",
                            "successive_minima", "closest_point", "distance_squared",
                            "certify_shortest", "certify_unique_closest")
__all__ += list(_EUCLIDEAN_MINIMA_EXPORTS)


_FILTRATION_LENGTH_EXPORTS = ("WindowBound", "LengthLower", "MinimaInterval", "FiltrationLengthLedger",
                              "FiltrationLengthCertificate", "certify_filtration_lengths")
__all__ += list(_FILTRATION_LENGTH_EXPORTS)


_LENGTH_SYNTHESIS_EXPORTS = ("LengthSynthesis", "IncidenceLengthSynthesis",
                             "synthesize_lengths", "synthesize_incidence_lengths")
__all__ += list(_LENGTH_SYNTHESIS_EXPORTS)


_LENGTH_REFINEMENT_EXPORTS = ("RefinedInterval", "RefinementLedger", "RefinementCertificate", "IncidenceRefinement",
                              "quadratic_content", "refine_lengths", "synthesize_refined_lengths", "refine_incidence_lengths")
__all__ += list(_LENGTH_REFINEMENT_EXPORTS)


_SYMBOLIC_PATH_EXPORTS = ("SymbolicPathGraph", "PathCertificate", "compare_lengths", "length_expression", "shortest_path")
__all__ += list(_SYMBOLIC_PATH_EXPORTS)


_SYMBOLIC_VECTOR_EXPORTS = ("VectorSearchResult", "symbolic_vector_candidates", "symbolic_shortest_vector")
__all__ += list(_SYMBOLIC_VECTOR_EXPORTS)


_LIGHTWEIGHT_SVP_EXPORTS = ("FirstMinimumCertificate", "LightweightVectorResult", "first_minimum_certificate", "lightweight_shortest_vector")
__all__ += list(_LIGHTWEIGHT_SVP_EXPORTS)


def __getattr__(name):
    if name in _LIGHTWEIGHT_SVP_EXPORTS:
        from importlib import import_module

        module = import_module(".lightweight_svp", __name__)
        for export in _LIGHTWEIGHT_SVP_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _SYMBOLIC_VECTOR_EXPORTS:
        from importlib import import_module

        module = import_module(".symbolic_shortest_vector", __name__)
        for export in _SYMBOLIC_VECTOR_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _SYMBOLIC_PATH_EXPORTS:
        from importlib import import_module

        module = import_module(".symbolic_shortest_path", __name__)
        for export in _SYMBOLIC_PATH_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _LENGTH_REFINEMENT_EXPORTS:
        from importlib import import_module

        module = import_module(".length_refinement", __name__)
        for export in _LENGTH_REFINEMENT_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _LENGTH_SYNTHESIS_EXPORTS:
        from importlib import import_module

        module = import_module(".length_synthesis", __name__)
        for export in _LENGTH_SYNTHESIS_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _FILTRATION_LENGTH_EXPORTS:
        from importlib import import_module

        module = import_module(".filtration_length_bounds", __name__)
        for export in _FILTRATION_LENGTH_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _EUCLIDEAN_MINIMA_EXPORTS:
        from importlib import import_module

        module = import_module(".euclidean_minima", __name__)
        for export in _EUCLIDEAN_MINIMA_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _CERTIFIED_GRAPH_EXPORTS:
        from importlib import import_module

        module = import_module(".certified_graph", __name__)
        for export in _CERTIFIED_GRAPH_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _DERIVED_CERTIFICATE_EXPORTS:
        from importlib import import_module

        module = import_module(".derived_certificates", __name__)
        for export in _DERIVED_CERTIFICATE_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _FACTORED_CERTIFICATE_EXPORTS:
        from importlib import import_module

        module = import_module(".factored_certificates", __name__)
        for export in _FACTORED_CERTIFICATE_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _CERTIFIED_GEOMETRY_EXPORTS:
        from importlib import import_module

        module = import_module(".certified_geometry", __name__)
        for export in _CERTIFIED_GEOMETRY_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _CERTIFICATE_EXPORTS:
        from importlib import import_module

        module = import_module(".geometric_certificates", __name__)
        for export in _CERTIFICATE_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _PARTITION_EXPORTS:
        from importlib import import_module

        module = import_module(".partition_geometry", __name__)
        for export in _PARTITION_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _RECIPROCAL_EXPORTS:
        from importlib import import_module

        module = import_module(".reciprocal_geometry", __name__)
        for export in _RECIPROCAL_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _EXTERIOR_EXPORTS:
        from importlib import import_module

        module = import_module(".exterior_geometry", __name__)
        for export in _EXTERIOR_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _LEVEL_EXPORTS:
        from importlib import import_module

        module = import_module(".level_geometry", __name__)
        for export in _LEVEL_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _TENSOR_EXPORTS:
        from importlib import import_module

        module = import_module(".tensor_geometry", __name__)
        for export in _TENSOR_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _ORTHOGONAL_EXPORTS:
        from importlib import import_module

        module = import_module(".orthogonal", __name__)
        for export in _ORTHOGONAL_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _BASIS_EXPORTS:
        from importlib import import_module

        module = import_module(".basis_construction", __name__)
        for export in _BASIS_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    if name in _CRYSTAL_FILTRATION_EXPORTS:
        from importlib import import_module

        module = import_module(".crystal_filtration", __name__)
        for export in _CRYSTAL_FILTRATION_EXPORTS:
            globals()[export] = getattr(module, export)
        return globals()[name]
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__():
    return sorted(set(globals()) | set(__all__))

from .quasicrystal import CutProject, quasicrystal

__all__ += ["CutProject", "quasicrystal"]

from .music import Note, music_notes, fibonacci_rhythm, midi_bytes, wav_bytes, write_music

__all__ += ["Note", "music_notes", "fibonacci_rhythm", "midi_bytes", "wav_bytes", "write_music"]
