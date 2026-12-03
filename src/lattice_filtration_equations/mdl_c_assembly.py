"""Assemble complete C records with the accepted B prefix; never score drafts."""
import json
from pathlib import Path

from .mdl_assembly import _load
from .mdl_b_assembly import CORPUS_B_TARGETS, assemble_corpus_b
from .mdl_measure import LANES, proof_digest
from .mdl_records import KINDS, NAME

C_BLOCKS = tuple(f"c{k:02d}" for k in range(1, 10))
C_ADDED_TARGETS = (
    "c01-weak-duality",
    "c02-weyl-weight-bound", "c02-weak-weyl-criterion", "c02-tableau-multiplicities",
    "c03-semistandard-basis", "c03-pieri-norm", "c03-pieri-product",
    "c04-tensor-product-weak-filtration",
    "c05-rectangular-filtration", "c05-affine-chart",
    "c06-chart-coefficient-spaces", "c06-tensor-norm-bounds",
    "c06-finite-orbit", "c06-filtered-forms",
    "c07-compose-weak-filtration", "c07-minimal-isotypic-detection",
    "c07-tensor-power-filtration",
    "c08-weighted-flag-pairing", "c08-weight-properties",
    "c08-optimal-flag", "c08-isotypic-occurrence",
    "c09-transference", "c09-flag-line-degree", "c09-maximal-weyl-slopes",
)
CORPUS_C_TARGETS = CORPUS_B_TARGETS + C_ADDED_TARGETS


def _b_prefix(root):
    prefix, shared = assemble_corpus_b(root)
    frozen = json.loads((root / "corpus-b" / "freeze.json").read_text(encoding="utf-8"))
    actual = [[lane, proof_digest(prefix[lane])] for lane in LANES]
    if (frozen.get("status") != "accepted" or frozen.get("digests") != actual
            or tuple(frozen.get("targets", ())) != CORPUS_B_TARGETS
            or tuple(frozen.get("common", ())) != shared):
        raise ValueError("the Corpus B prefix differs from its accepted freeze")
    return prefix, shared


def _inventory(records):
    return tuple((record.name, record.kind) for record in records)


def _overlay(clean, replacements):
    changes = {r.name: r for r in replacements}
    originals = {r.name: r for r in clean}
    if (len(changes) != len(replacements)
            or not changes.keys() <= originals.keys()
            or any(r.kind not in {"proof", "lemma"} or r.kind != originals[r.name].kind
                   for r in replacements)):
        raise ValueError("presentation overlays must preserve the Corpus C proof inventory")
    return tuple(changes.get(record.name, record) for record in clean)


def _validate_links(records, targets):
    """Check only the ordered dependency skeleton, not meaning or size."""
    seen = {}
    for r in records:
        if r.kind not in KINDS or not NAME.fullmatch(r.name) or r.name in seen:
            raise ValueError("invalid or duplicate Corpus C record")
        if not r.body.strip() or len(set(r.refs)) != len(r.refs) or any(x not in seen for x in r.refs):
            raise ValueError("empty record or unresolved Corpus C dependency")
        seen[r.name] = r.kind
    if any(seen.get(x) not in {"definition", "statement", "lemma"} for x in targets):
        raise ValueError("a scope target lacks a statement")


def assemble_corpus_c(root):
    root = Path(root)
    prefix, shared = _b_prefix(root)
    path = root / "corpus-c"
    background = _load(path, "c-common")
    clean = sum((_load(path, f"{key}-clean") for key in C_BLOCKS), ())
    source = sum((_load(path, f"{key}-original") for key in C_BLOCKS), ())
    if _inventory(source) != _inventory(clean):
        raise ValueError("source and conventional Corpus C inventories differ")
    category = _overlay(clean, _load(path, "category-overrides"))
    hybrid = _overlay(clean, _load(path, "hybrid-overrides"))
    tails = (
        source, clean,
        _load(path, "category-background") + category,
        _load(path, "hybrid-background") + hybrid,
    )
    packets = {lane: prefix[lane] + background + tail for lane, tail in zip(LANES, tails)}
    for records in packets.values():
        _validate_links(records, CORPUS_C_TARGETS)
    return packets, shared + tuple(record.name for record in background)
