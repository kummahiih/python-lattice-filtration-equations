"""Audit the archived MNIST pruning measurements without NumPy or model downloads.

Only rerunning the benchmark can verify the underlying images, weights,
determinants, fitted logits and per-image standard errors.
"""
import json
from math import isfinite, sqrt
from pathlib import Path
import runpy
from statistics import mean, stdev
import unittest
from zipfile import ZipFile


PAPER = Path(__file__).resolve().parents[1] / "paper" / "neural-pruning"
METHODS = {"flag", "guard", "score", "magnitude", "unrefitted", "greedy"}


def segments(orders, loss):
    """Reconstruct the guard using calibration losses between common ranks."""
    f, s = orders["flag"], orders["score"]
    common = [r for r in range(len(f)+1) if set(f[:r]) == set(s[:r])]
    cuts, order = [], []
    for a, b in zip(common, common[1:]):
        # Endpoint prefix sets agree, so only interior ranks can veto a change.
        accept = all(loss("flag", r) <= loss("score", r) for r in range(a+1, b))
        cuts.append([a, b, accept])
        order.extend((f if accept else s)[a:b])
    return cuts, order


class PretrainedPruningTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((PAPER / "results.json").read_text(encoding="utf-8"))

    def test_paper_and_proof_sources_match_archive(self):
        expected = runpy.run_path(str(PAPER / "package.py"))["files"]()
        with ZipFile(PAPER / "guarded-pruning-lean.zip") as archive:
            self.assertEqual(archive.namelist(), sorted(expected))
            for name, content in expected.items():
                with self.subTest(member=name):
                    self.assertTrue(archive.read(name) == content, name)
                    if name != "LICENSE":
                        self.assertNotIn(b"python-lattice-filtration-equations", content)

    def test_simultaneous_guard(self):
        # Independent enumeration, exact strict gain and all six archived fits.
        replay = runpy.run_path(str(PAPER / "reachability.py"))
        replay["exhaustive"]()
        replay["separation"]()
        replay["replay"]()

    def test_exposed_budgets(self):
        differences = []
        for i, fold in enumerate(self.data["calibrations"]):
            self.assertEqual(fold["design_rank"], 255 if i == 1 else 256)
            self.assertEqual(fold["zero_features"], [48] if i == 1 else [])
            self.assertIn(8, fold["ranks"])
            for r in fold["ranks"][1:-1]:
                row = self.data["budgets"][r]
                differences.append(row["flag"]["by_fold"][i][0] - row["score"]["by_fold"][i][0])
        self.assertEqual(len(differences), 40)
        self.assertEqual(sum(d > 0 for d in differences), 36)
        self.assertEqual(differences.count(0), 4)
        for row in self.data["budgets"][1:-1]:
            self.assertGreater(row["flag"]["loss"]["mean"], row["score"]["loss"]["mean"])

    def test_conditional_transfer_diagnostics(self):
        bounds = self.data["design_comparison"]
        self.assertEqual([round(x["factor"], 2) for x in bounds],
                         [140.72, 16.53, 16.00, 39.82, 12.81])
        for i, x in enumerate(bounds):
            lo, hi = x["lower"], x["upper"]
            self.assertTrue(0 < lo <= hi and isfinite(hi))
            self.assertAlmostEqual(x["factor"], hi/lo)
            for row in self.data["budgets"]:
                for result in row.values():
                    train = result["train_by_fold"][i][0]
                    test = result["by_fold"][i][0]
                    self.assertLessEqual(lo*train, test + 1e-10)
                    self.assertLessEqual(test, hi*train + 1e-10)

    def test_group_profiles_and_paths(self):
        data = self.data
        self.assertEqual((data["folds"], data["calibration_n"], data["width"]), (5, 4096, 16))
        self.assertEqual(len(data["calibrations"]), 5)
        self.assertEqual(set(data["methods"]), METHODS)
        self.assertEqual(len(data["budgets"]), 17)
        self.assertLess(data["reference_max_error"], 2e-5)
        for i, fold in enumerate(data["calibrations"]):
            orders = fold["orders"]
            self.assertEqual(set(orders), METHODS)
            for path in orders.values():
                self.assertEqual(sorted(path), list(range(16)))
            self.assertEqual(orders["score"], sorted(range(16), key=fold["singletons"].__getitem__))
            self.assertEqual(orders["greedy"][0], orders["score"][0])
            self.assertGreater(fold["ridge"], 0)
            self.assertGreater(fold["min_runner_up_gap"], 0)
            cost, sets = zip(*fold["profile"])
            self.assertEqual(len(cost), 17)
            for r, labels in enumerate(sets):
                self.assertEqual(len(set(labels)), r)
                self.assertEqual(labels, sorted(set(labels).intersection(range(16))))
            # A strict supporting price lies between every left and right slope.
            ranks = [0]
            for r in range(1, 16):
                left = max((cost[r]-cost[a])/(r-a) for a in range(r))
                right = min((cost[b]-cost[r])/(b-r) for b in range(r+1, 17))
                if left < right:
                    ranks.append(r)
            ranks.append(16)
            self.assertEqual(ranks, fold["ranks"])
            for a, b in zip(ranks, ranks[1:]):
                self.assertLess(set(sets[a]), set(sets[b]))
                self.assertEqual(orders["flag"][a:b], sorted(set(sets[b])-set(sets[a])))

            def loss(method, r):
                return data["budgets"][r][method]["train_by_fold"][i][0]

            cuts, path = segments(orders, loss)
            self.assertEqual((fold["segments"], orders["guard"]), (cuts, path))
            self.assertEqual(path, orders["score"])  # Empirical result in this archive.
            for r, row in enumerate(data["budgets"]):
                self.assertLessEqual(loss("guard", r), loss("score", r))
                seen = {}
                for method, order in orders.items():
                    if r:
                        self.assertLessEqual(loss(method, r-1), loss(method, r))
                    if r == 1:
                        self.assertAlmostEqual(loss(method, r), fold["singletons"][order[0]])
                    key = frozenset(order[:r])
                    value = row[method]["train_by_fold"][i], row[method]["by_fold"][i]
                    self.assertEqual(value, seen.setdefault(key, value))

    def test_held_out_statistics(self):
        data = self.data
        self.assertEqual((data["test_n"], data["original_correct"]), (10000, 9890))
        baseline = data["budgets"][0]["score"]
        self.assertAlmostEqual(baseline["accuracy"]["mean"], 98.9)
        self.assertAlmostEqual(baseline["loss"]["mean"], 0)
        self.assertEqual(baseline["disagree"]["mean"], 0)
        self.assertAlmostEqual(data["budgets"][8]["score"]["loss"]["mean"], 20.934797096)
        self.assertAlmostEqual(data["budgets"][8]["flag"]["loss"]["mean"], 29.945560948)
        for r, row in enumerate(data["budgets"]):
            self.assertEqual(set(row), METHODS)
            self.assertEqual(row["guard"], row["score"])
            for name, result in row.items():
                with self.subTest(budget=r, method=name):
                    self.assertEqual(len(result["by_fold"]), 5)
                    self.assertEqual(len(result["train_by_fold"]), 5)
                    for penalized, raw in result["train_by_fold"]:
                        self.assertTrue(0 <= raw <= penalized and isfinite(penalized))
                    for j, values in enumerate(zip(*result["train_by_fold"])):
                        self.assertAlmostEqual(mean(values), result["train"][j])
                    for loss, accuracy, disagree in result["by_fold"]:
                        self.assertTrue(0 <= loss and isfinite(loss))
                        self.assertLessEqual(abs(accuracy-98.9), disagree+1e-10)
                        for pct in accuracy, disagree:
                            self.assertTrue(0 <= pct <= 100)
                            self.assertAlmostEqual(100*pct, round(100*pct))
                    for j, key in enumerate(("loss", "accuracy", "disagree")):
                        stats = result[key]
                        values = [v[j] for v in result["by_fold"]]
                        self.assertAlmostEqual(mean(values), stats["mean"])
                        self.assertAlmostEqual(stdev(values), stats["fold_sd"])
                        self.assertTrue(0 <= stats["image_se"] and isfinite(stats["image_se"]))
                        if r in (0, 16) and key != "loss":
                            p = stats["mean"]
                            self.assertAlmostEqual(stats["image_se"], sqrt(p*(100-p)/9999))
                        if key == "disagree":
                            continue
                        delta = result["minus_score"][key]
                        paired = [x-y[j] for x, y in zip(values, row["score"]["by_fold"])]
                        self.assertAlmostEqual(mean(paired), delta["mean"])
                        self.assertAlmostEqual(stdev(paired), delta["fold_sd"])
                        a, b = stats["image_se"], row["score"][key]["image_se"]
                        self.assertTrue(abs(a-b)-1e-10 <= delta["image_se"] <= a+b+1e-10)
                        if name == "score":
                            self.assertEqual(delta["image_se"], 0)

    def test_scalar_paths_and_local_oracle(self):
        data = json.loads((PAPER / "scalar.json").read_text(encoding="utf-8"))
        self.assertEqual(set(data["rows"]), set(map(str, range(1, 8))))
        self.assertEqual(data["stages"][0], [])
        self.assertEqual(data["stages"][-1], list(range(8)))
        for stage in data["stages"]:
            self.assertEqual(stage, sorted(data["flag"][:len(stage)]))
        for method in ("flag", "score", "guard"):
            self.assertEqual(sorted(data[method]), list(range(8)))
        _, path = segments(data, lambda method, r: data["rows"][str(r)][method]["train"])
        self.assertEqual(path, data["guard"])
        self.assertEqual(path, data["score"])
        for rank, row in data["rows"].items():
            self.assertEqual(set(row), {"flag", "guard", "score", "oracle"})
            seen = {}
            for method, result in row.items():
                ids = tuple(result["deleted"])
                self.assertEqual(len(ids), int(rank))
                self.assertEqual(list(ids), sorted(set(ids).intersection(range(8))))
                if method != "oracle":
                    self.assertEqual(list(ids), sorted(data[method][:int(rank)]))
                self.assertEqual(result, seen.setdefault(ids, result))
                self.assertLessEqual(row["oracle"]["train"], result["train"])
                self.assertTrue(0 <= result["correct"] <= 10000)
                for key in ("train", "local", "loss"):
                    self.assertTrue(0 < result[key] and isfinite(result[key]))


class PublishedPruningTests(unittest.TestCase):
    """certXiv:2701.00007v1, §§7–8. Expected values transcribed from the PDF.

    Recompute the table entries and safe paths from the archived measurements,
    without using the experiment, guard implementation or printed summaries.
    """

    def check_paths(self, orders, loss, comparisons, wins):
        # Extend every safe nested sequence by strict set inclusion. Collapse
        # identical masks before counting paths, even when both names apply.
        paths = [(frozenset(),)]
        distinct, better = [], []
        for r in range(1, len(orders["score"]) + 1):
            flag, score = (frozenset(orders[m][:r]) for m in ("flag", "score"))
            choices = {score}
            if flag != score:
                distinct.append(r)
                f, s = loss("flag", r), loss("score", r)
                self.assertNotEqual(f, s)
                if f < s:
                    better.append(r)
                    choices.add(flag)
            paths = [path + (mask,) for path in paths for mask in choices if path[-1] < mask]
        self.assertEqual(len(distinct), comparisons)
        self.assertEqual(better, wins)
        score = orders["score"]
        self.assertEqual(paths, [tuple(frozenset(score[:r]) for r in range(len(score) + 1))])

    def check_scalar(self, data):
        # Page 12. Local calibration objective (train), then top-1 percentages.
        # The stored field named local measures a different, held-out quantity.
        table = (
            (0.420, 0.420, 0.420, 98.89, 98.89, 98.89),
            (2.349, 2.349, 0.902, 98.40, 98.40, 98.74),
            (4.280, 2.874, 1.692, 97.63, 98.32, 98.51),
            (5.917, 8.454, 4.380, 95.71, 94.55, 97.37),
            (14.386, 12.829, 7.894, 79.28, 83.67, 89.39),
            (18.994, 18.994, 13.219, 57.66, 57.66, 49.03),
            (28.231, 28.231, 23.793, 41.78, 41.78, 40.94),
        )
        methods = ("flag", "score", "oracle")
        for r, expected in enumerate(table, 1):
            row = data["rows"][str(r)]
            losses = tuple(round(row[m]["train"], 3) for m in methods)
            accuracy = tuple(row[m]["correct"] / 100 for m in methods)
            self.assertEqual(losses + accuracy, expected, r)
        row = data["rows"]["4"]
        self.assertEqual(tuple(round(row[m]["loss"], 3) for m in ("flag", "score")),
                         (168.375, 150.186))
        self.assertEqual(data["flag"], [4, 5, 0, 2, 3, 7, 1, 6])
        self.assertEqual(data["score"], [4, 5, 7, 3, 2, 0, 1, 6])
        self.check_paths(data, lambda m, r: data["rows"][str(r)][m]["train"], 3, [4])

    def check_grouped(self, data):
        # Page 11. Recompute mean logit errors and accuracies across five fits.
        table = {
            0: (0, 0, 0, 98.900, 98.900, 98.900),
            2: (5.296, 2.316, 2.316, 98.858, 98.802, 98.802),
            4: (10.508, 6.212, 6.212, 98.684, 98.820, 98.820),
            6: (15.783, 12.943, 12.943, 98.498, 98.580, 98.580),
            8: (29.946, 20.935, 20.935, 98.248, 98.380, 98.380),
            10: (49.199, 45.801, 45.801, 97.612, 97.372, 97.372),
            12: (96.838, 82.413, 82.413, 94.920, 95.518, 95.518),
            14: (203.491, 194.983, 194.983, 86.700, 87.302, 87.302),
        }
        budgets = data["budgets"]

        def average(r, method, column):
            return round(mean(x[column] for x in budgets[r][method]["by_fold"]), 3)

        for r, expected in table.items():
            self.assertEqual(tuple(average(r, m, c) for c in (0, 1)
                                   for m in ("flag", "guard", "score")), expected, r)
        self.assertEqual(tuple(average(8, m, 0) for m in ("magnitude", "unrefitted", "greedy")),
                         (22.483, 23.518, 20.994))
        self.assertEqual((average(12, "greedy", 0), average(12, "greedy", 1)), (75.909, 95.948))
        paired = budgets[8]["flag"]["minus_score"]
        self.assertEqual(tuple(round(paired[m][k], 3) for m in ("loss", "accuracy")
                               for k in ("mean", "image_se")), (9.011, 0.204, -0.132, 0.101))
        self.assertEqual(len(data["calibrations"]), 5)
        for i, fit in enumerate(data["calibrations"]):
            self.assertEqual(fit["segments"], [[0, 16, False]] if i == 0 else
                             [[0, 14, False], [14, 16, False]])
            self.check_paths(fit["orders"], lambda m, r: budgets[r][m]["train_by_fold"][i][0],
                             15 if i == 0 else 14, [] if i == 3 else [11])

    def test_scalar_values_and_negative_controls(self):
        data = json.loads((PAPER / "scalar.json").read_text(encoding="utf-8"))
        self.check_scalar(data)
        row = data["rows"]["4"]
        for change in (dict(train=9), dict(correct=0), dict(loss=1)):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                altered = dict(row, flag=dict(row["flag"], **change))
                self.check_scalar(dict(data, rows={**data["rows"], "4": altered}))

    def test_grouped_values_and_negative_controls(self):
        data = json.loads((PAPER / "results.json").read_text(encoding="utf-8"))
        self.check_grouped(data)
        # Reverse just the first fit's win and keep the aggregate consistent.
        flag = data["budgets"][11]["flag"]
        flag["train_by_fold"][0][0] = 61.0
        flag["train"][0] = mean(x[0] for x in flag["train_by_fold"])
        with self.assertRaises(AssertionError):
            self.check_grouped(data)
        data = json.loads((PAPER / "results.json").read_text(encoding="utf-8"))
        data["budgets"][10]["flag"]["by_fold"][0][1] -= 2
        with self.assertRaises(AssertionError):
            self.check_grouped(data)
