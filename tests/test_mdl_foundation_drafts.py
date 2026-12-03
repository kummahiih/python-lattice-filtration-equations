"""Structural checks only: no tokenization, encoding, or proof-length measurement."""
import json
from pathlib import Path
import unittest

DRAFT = (Path(__file__).resolve().parents[1]
         / "research" / "mdl" / "corpus-a" / "foundations")
TARGETS = {
    "a01-places", "a01-lattices", "a01-euclidean-bridge",
    "a01-equation-10-1", "a01-degree-and-slope", "a01-invariance",
    "a01-equation-10-2", "a02-additivity", "a02-index", "a02-images",
    "a02-duality", "a02-tensor-exterior", "a02-scaling", "a02-finiteness",
    "a02-attainment-and-semistability", "a03-slope-vanishing",
}


def _load(stem):
    return json.loads((DRAFT / f"{stem}.json").read_text(encoding="utf-8"))


def _assemble(suffix, *, rules=(), overrides=None):
    overrides = {} if overrides is None else overrides
    a1, a2, a3 = (_load(f"a{i:02}-{suffix}") for i in range(1, 4))
    shared = _load("common")
    bridge = _load("common-bridge")
    known_ids = {row["name"] for row in a1 + a2 + a3}
    if not set(overrides) <= known_ids:
        raise ValueError("override alters the target register")

    def rewrite(rows):
        return [overrides.get(row["name"], row) for row in rows]

    return shared + list(rules) + rewrite(a1) + bridge + rewrite(a2) + rewrite(a3)


class FoundationDraftTests(unittest.TestCase):
    def assert_closed(self, records):
        by_id = {}
        for record in records:
            name = record["name"]
            self.assertNotIn(name, by_id)
            self.assertTrue(set(record["refs"]) <= by_id.keys(), name)
            self.assertTrue(record["body"].strip())
            by_id[name] = record
        for target in TARGETS:
            self.assertIn(by_id[target]["kind"], {"definition", "statement", "lemma"})
        for target in TARGETS:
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

    def test_override_cannot_silently_change_inventory(self):
        with self.assertRaisesRegex(ValueError, "target register"):
            _assemble("clean", overrides={"unlisted-target": {}})
