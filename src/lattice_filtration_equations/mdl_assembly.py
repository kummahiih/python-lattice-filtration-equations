"""Assemble the checked-in Corpus A draft records without tokenizing or scoring."""
import json
from pathlib import Path

from .mdl_measure import LANES
from .mdl_records import KINDS, NAME, Record

CORPUS_A_TARGETS = (
    "a01-places", "a01-lattices", "a01-euclidean-bridge",
    "a01-equation-10-1", "a01-degree-and-slope", "a01-invariance",
    "a01-equation-10-2", "a02-additivity", "a02-index", "a02-images",
    "a02-duality", "a02-tensor-exterior", "a02-scaling", "a02-finiteness",
    "a02-attainment-and-semistability", "a03-slope-vanishing",
    "a04-threshold-exists-unique", "a04-threshold-containment",
    "a05-shift", "a05-chain-bounds", "a06-canonical-slopes",
    "a06-characterization-unique", "a06-characterization-vertices", "a06-transport",
    "a07-polygon-and-slopes", "a08-euclidean-module",
    "a09-intro-det", "a09-parallelogram", "a09-rank-one", "a10-proper-term",
    "a11-candidate-polygon", "a11-recover-terms",
)


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key}")
        result[key] = value
    return result


def _load(root, stem):
    path = root / (stem + ".json")
    items = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_keys)
    if not isinstance(items, list):
        raise ValueError(f"{path}: expected an ordered list of proof records")
    records = []
    for item in items:
        if (not isinstance(item, dict) or set(item) != {"kind", "name", "refs", "body"}
                or not isinstance(item["kind"], str) or item["kind"] not in KINDS
                or not isinstance(item["name"], str) or not NAME.fullmatch(item["name"])
                or not isinstance(item["refs"], list)
                or any(not isinstance(ref, str) or not NAME.fullmatch(ref) for ref in item["refs"])
                or not isinstance(item["body"], str) or not item["body"].strip()):
            raise ValueError(f"{path}: invalid proof record")
        records.append(Record(item["kind"], item["name"], tuple(item["refs"]), item["body"]))
    return tuple(records)


def assemble_corpus_a(root):
    """Return {lane: ordered Records} and the ordered common-record identifiers.

    No equivalence decision, content freeze or score is implied by assembly.
    The hybrid draft intentionally uses the conventional records unchanged.
    """
    root = Path(root)
    foundation = root / "foundations"
    thresholds = root / "thresholds"
    polygons = root / "polygons"
    common = _load(foundation, "common")
    bridge = _load(foundation, "common-bridge")
    intro = _load(polygons, "common-intro-proof")
    early = _load(polygons, "a09-original-early") + _load(thresholds, "a08-original-early")

    def substantive(suffix):
        return (_load(foundation, f"a01-{suffix}") + bridge
                + _load(foundation, f"a02-{suffix}") + _load(foundation, f"a03-{suffix}")
                + _load(thresholds, f"a04-a05-{suffix}") + _load(thresholds, f"a06-a08-{suffix}")
                + _load(polygons, f"a09-a11-{suffix}") + intro)

    clean = substantive("clean")
    rules = _load(foundation, "category-rules") + _load(polygons, "category-extra-rules")
    changes = sum((_load(folder, "category-overrides") for folder in
                   (foundation, thresholds, polygons)), ())
    by_name = {r.name: r for r in clean}
    overrides = {r.name: r for r in changes}
    if (len(overrides) != len(changes) or not overrides.keys() <= by_name.keys()
            or any(r.kind != by_name[r.name].kind for r in changes)):
        raise ValueError("category overlays do not preserve the declared inventory")

    streams = dict(zip(LANES, (
        common + early + substantive("original"),
        common + clean,
        common + rules + tuple(overrides.get(r.name, r) for r in clean),
        common + clean,
    )))
    return streams, tuple(r.name for r in common + bridge + intro)
