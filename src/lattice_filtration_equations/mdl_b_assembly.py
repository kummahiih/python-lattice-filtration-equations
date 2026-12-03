"""Assemble the Corpus B structural drafts without tokenizing or scoring."""
import json
from pathlib import Path

from .mdl_assembly import CORPUS_A_TARGETS, _load, assemble_corpus_a
from .mdl_measure import LANES, proof_digest

B_ADDED_TARGETS = (
    "b01-determinant-cut", "b01-determinant-sandwich", "b02-cut-containment",
    "b02-cut-determinant", "b02-cut-order-and-chain", "b03-mass-and-minima",
    "b04-successive-thresholds", "b04-variational-product", "b04-quotient-piece-bounds",
    "b04-minima-smoothing", "b05-module-threshold", "b05-module-lines",
    "b06-determinant-comparison", "b07-intersection-determinant",
)
CORPUS_B_TARGETS = CORPUS_A_TARGETS + B_ADDED_TARGETS
BLOCKS = ("b01-b02", "b03-b04", "b05-b06", "b07")


def assemble_corpus_b(root):
    """Return each frozen A prefix followed by its own reviewed-scope B draft."""
    root = Path(root)
    a_root, b_root = root / "corpus-a", root / "corpus-b"
    prefix, shared_a = assemble_corpus_a(a_root)
    freeze = json.loads((a_root / "freeze.json").read_text(encoding="utf-8"))
    actual = [[lane, proof_digest(prefix[lane])] for lane in LANES]
    if (freeze.get("status") != "accepted" or freeze.get("digests") != actual
            or tuple(freeze.get("targets", ())) != CORPUS_A_TARGETS
            or tuple(freeze.get("common", ())) != shared_a):
        raise ValueError("the Corpus A prefix differs from its accepted freeze")

    background = _load(b_root, "b-common")
    clean = sum((_load(b_root, f"{block}-clean") for block in BLOCKS), ())
    source = sum((_load(b_root, f"{block}-original") for block in BLOCKS), ())
    changes = _load(b_root, "category-overrides")
    overrides = {r.name: r for r in changes}
    by_name = {r.name: r for r in clean}
    if (len(overrides) != len(changes) or not overrides.keys() <= by_name.keys()
            or any(r.kind != by_name[r.name].kind for r in changes)):
        raise ValueError("category overlays do not preserve the Corpus B inventory")
    tails = (source, clean, tuple(overrides.get(r.name, r) for r in clean), clean)
    packets = {lane: prefix[lane] + background + tail for lane, tail in zip(LANES, tails)}
    return packets, shared_a + tuple(r.name for r in background)
