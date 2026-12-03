"""Structural checks only: no tokenization, encoding, or proof-length measurement."""
import json
from pathlib import Path
import unittest

DRAFT = (Path(__file__).resolve().parents[1]
         / "research" / "mdl" / "corpus-a" / "foundations")
THRESHOLDS = DRAFT.parent / "thresholds"
POLYGONS = DRAFT.parent / "polygons"
POLYGON_TARGETS = {
    "a09-intro-det", "a09-parallelogram", "a09-rank-one", "a10-proper-term",
    "a11-candidate-polygon", "a11-recover-terms",
}
THRESHOLD_TARGETS = {
    "a04-threshold-exists-unique", "a04-threshold-containment",
    "a05-shift", "a05-chain-bounds", "a06-canonical-slopes",
    "a06-characterization-unique", "a06-characterization-vertices", "a06-transport",
    "a07-polygon-and-slopes", "a08-euclidean-module",
}
TARGETS = {
    "a01-places", "a01-lattices", "a01-euclidean-bridge",
    "a01-equation-10-1", "a01-degree-and-slope", "a01-invariance",
    "a01-equation-10-2", "a02-additivity", "a02-index", "a02-images",
    "a02-duality", "a02-tensor-exterior", "a02-scaling", "a02-finiteness",
    "a02-attainment-and-semistability", "a03-slope-vanishing",
}


def _load(stem, directory=DRAFT):
    return json.loads((directory / f"{stem}.json").read_text(encoding="utf-8"))


def _assemble(suffix, *, rules=(), overrides=None, thresholds=False, polygons=False):
    overrides = {} if overrides is None else overrides
    a1, a2, a3 = (_load(f"a{i:02}-{suffix}") for i in range(1, 4))
    shared = _load("common")
    bridge = _load("common-bridge")
    early, tail = [], []
    if thresholds or polygons:
        tail = _load(f"a04-a05-{suffix}", THRESHOLDS) + _load(f"a06-a08-{suffix}", THRESHOLDS)
        if suffix == "original":
            early = _load("a08-original-early", THRESHOLDS)
    if polygons:
        tail += _load(f"a09-a11-{suffix}", POLYGONS) + _load("common-intro-proof", POLYGONS)
        if suffix == "original":
            early = _load("a09-original-early", POLYGONS) + early
    known_ids = {row["name"] for row in early + a1 + a2 + a3 + tail}
    if not set(overrides) <= known_ids:
        raise ValueError("override alters the target register")

    def rewrite(rows):
        return [overrides.get(row["name"], row) for row in rows]

    return shared + list(rules) + early + rewrite(a1) + bridge + rewrite(a2 + a3 + tail)


class FoundationDraftTests(unittest.TestCase):
    def assert_closed(self, records, targets=TARGETS):
        by_id = {}
        for record in records:
            name = record["name"]
            self.assertNotIn(name, by_id)
            self.assertTrue(set(record["refs"]) <= by_id.keys(), name)
            self.assertTrue(record["body"].strip())
            by_id[name] = record
        for target in targets:
            self.assertIn(by_id[target]["kind"], {"definition", "statement", "lemma"})
        for target in targets:
            if by_id[target]["kind"] == "statement":
                self.assertEqual(by_id[target + "-proof"]["kind"], "proof")
                self.assertIn(target, by_id[target + "-proof"]["refs"])
        return by_id

    def test_matched_targets_and_shared_imports(self):
        conventional = self.assert_closed(_assemble("clean"))
        original = self.assert_closed(_assemble("original"))
        rules = _load("category-rules")
        changes = _load("category-overrides")
        overrides = {row["name"]: row for row in changes}
        self.assertEqual(len(overrides), len(changes))
        category = self.assert_closed(_assemble("clean", rules=rules, overrides=overrides))
        for item in _load("common") + _load("common-bridge"):
            self.assertEqual(conventional[item["name"]], original[item["name"]])
            self.assertEqual(conventional[item["name"]], category[item["name"]])
        self.assertEqual({name for name in conventional
                          if conventional[name] != category[name]}, overrides.keys())
        for row in rules:
            self.assertNotIn(row["name"], original)
            self.assertNotIn(row["name"], conventional)
            users = [change for change in changes if row["name"] in change["refs"]]
            self.assertTrue(users)
        self.assertEqual(category["a03-slope-vanishing"], conventional["a03-slope-vanishing"])

    def test_threshold_extension_and_early_original_statement(self):
        targets = TARGETS | THRESHOLD_TARGETS
        conventional = self.assert_closed(_assemble("clean", thresholds=True), targets)
        original = self.assert_closed(_assemble("original", thresholds=True), targets)
        overrides = {row["name"]: row for row in _load("category-overrides")}
        changes = _load("category-overrides", THRESHOLDS)
        self.assertTrue(all(row["name"] not in overrides for row in changes))
        overrides.update({row["name"]: row for row in changes})
        rules = _load("category-rules")
        category = self.assert_closed(
            _assemble("clean", rules=rules, overrides=overrides, thresholds=True), targets
        )
        self.assertLess(list(original).index("a08-euclidean-module"),
                        list(original).index("a01-places"))
        self.assertGreater(list(original).index("a08-euclidean-module-proof"),
                           list(original).index("a07-polygon-and-slopes"))
        self.assertEqual({name for name in conventional
                          if conventional[name] != category[name]}, overrides.keys())
        self.assertEqual(category["a05-chain-bounds"], conventional["a05-chain-bounds"])

    def test_all_selected_units_have_targets_and_source_proofs(self):
        targets = TARGETS | THRESHOLD_TARGETS | POLYGON_TARGETS
        original = self.assert_closed(_assemble("original", polygons=True), targets)
        conventional = self.assert_closed(_assemble("clean", polygons=True), targets)
        hybrid = self.assert_closed(_assemble("clean", polygons=True), targets)
        changes = (_load("category-overrides") + _load("category-overrides", THRESHOLDS)
                   + _load("category-overrides", POLYGONS))
        overrides = {row["name"]: row for row in changes}
        self.assertEqual(len(overrides), len(changes))
        rules = _load("category-rules") + _load("category-extra-rules", POLYGONS)
        category = self.assert_closed(
            _assemble("clean", rules=rules, overrides=overrides, polygons=True), targets
        )
        self.assertEqual(conventional, hybrid)
        self.assertEqual({name for name in conventional
                          if conventional[name] != category[name]}, overrides.keys())
        self.assertEqual(original["a09-intro-det-proof"], conventional["a09-intro-det-proof"])
        self.assertEqual(category["a09-intro-det-proof"], conventional["a09-intro-det-proof"])
        self.assertLess(list(original).index("a09-intro-det"),
                        list(original).index("a08-euclidean-module"))
        self.assertIn("ce-rank-neighbors", category["a10-proper-term"]["refs"])
        self.assertIn("ce-rank-neighbors", category["a11-recover-terms"]["refs"])

    def test_override_cannot_silently_change_inventory(self):
        with self.assertRaisesRegex(ValueError, "target register"):
            _assemble("clean", overrides={"unlisted-target": {}})
