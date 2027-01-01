"""CCXXVIII. Guarded nesting, calibration and executable benchmark."""
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from sympy import Matrix, Rational, diag, eye

from lattice_filtration_equations.neural_fixture import walsh_layer
from lattice_filtration_equations.neural_pruning import hierarchy, main, refit


def report(args, layer=None):
    with TemporaryDirectory() as directory, redirect_stdout(StringIO()) as out:
        if layer is not None:
            filename = Path(directory) / "layer.json"
            filename.write_text(json.dumps(layer), encoding="utf-8")
            args = [str(filename)] + args
        main(args)
        return json.loads(out.getvalue())


class NeuralCliTests(unittest.TestCase):
    def test_default_benchmark(self):
        data = report(["--budget", "8"])
        self.assertEqual(len(data["results"]), 1)
        row = data["results"][0]
        self.assertEqual(row["oracle"], row["flag"])
        self.assertEqual(row["guarded"], row["flag"])
        self.assertEqual(row["scores"]["loss"], "16")
        self.assertEqual(row["flag"]["loss"], "16/3")
        self.assertEqual(row["flag"]["deleted"], list(range(8, 16)))

    def test_rejection_with_strict_scores_and_a_winning_stage(self):
        W, H = walsh_layer()
        H[:8, :8] *= Rational(99999, 100000)
        path = hierarchy(W, H)
        self.assertEqual(path.score_loss[1], Rational(99999, 100000))
        self.assertEqual(path.flag_loss[1], 1)
        self.assertEqual(path.order, tuple(range(16)))
        self.assertEqual(path.loss[8], Rational(99999, 6250))
        self.assertEqual(path.flag_loss[8], Rational(16, 3))
        # Integer input preserves the ratio and allows an independent CLI run.
        scale = lcm(*(int(v.q) for v in H))
        data = {"W": [[1]*16], "H": [[int(scale*v) for v in row] for row in H.tolist()]}
        row = report(["--budget", "8"], data)["results"][0]
        self.assertEqual(row["scores"], row["guarded"])
        self.assertEqual(row["flag"], row["oracle"])
        self.assertEqual(row["best_of_two"], row["flag"])

    def test_guard_splices_two_paths(self):
        # The shear fails the first test. The Walsh proposal passes the next.
        W, H = walsh_layer()
        W = diag(eye(3), W)
        H = diag(Matrix([[1, 0, 0], [0, 2, 4], [0, 4, 11]]), 100*H)
        path = hierarchy(W, H)
        self.assertEqual(path.order, (1, 0, 2) + tuple(range(11, 19)) + tuple(range(3, 11)))
        self.assertLess(path.loss[1], path.flag_loss[1])
        self.assertLess(path.loss[11], path.score_loss[11])
        for r, value in enumerate(path.loss):
            self.assertLessEqual(value, path.score_loss[r])
            self.assertEqual(value, refit(W, H, path.order[:r])[1])

    def test_grouping_keeps_global_scores_and_global_loss(self):
        W, H = eye(3), Matrix([[1, 0, 0], [0, 2, 4], [0, 4, 11]])
        path = hierarchy(W, H, group_size=1, max_block=1)
        self.assertEqual(path.proposal.order, (0, 1, 2))
        self.assertEqual(path.order, (1, 0, 2))
        self.assertEqual(path.loss[1], Rational(6, 11))
        with self.assertRaises(ValueError):
            hierarchy(W, H, group_size=0)
        data = report(["--group-size", "1"],
                      {"W": [[1, 0, 1, 1]], "H": [[2, 0, 0, 0], [0, 0, 0, 0],
                                                  [0, 0, 2, 1], [0, 0, 1, 2]]})
        self.assertEqual(len(data["results"]), 4)
        self.assertEqual(data["results"][1]["scores"]["deleted"], [2])
        self.assertNotIn("oracle", data["results"][1])

    def test_test_data_never_choose_the_model(self):
        calibration = {"W": [[1, 1]], "X": [[1, 0], [1, 1]]}
        args = ["--budget", "1", "--no-oracle"]
        baseline = report(args, calibration)
        data = report(args, {**calibration, "X_test": [[0, 1], [1, 0]]})
        self.assertEqual(baseline["guarded_order"], data["guarded_order"])
        model = data["results"][0]["guarded"]
        self.assertEqual(model, {"deleted": [1], "keep": [0], "weights": [["3/2"]],
                                 "loss": "1/4", "test_loss": "5/8"})
        direct = report(args, {"W": [[1, 1]], "H": [[1, 0.5], [0.5, 0.5]]})
        self.assertEqual(baseline, direct)
        empty = report(["--budget", "2"], calibration)
        self.assertEqual(empty["results"][0]["guarded"]["weights"], [[]])

    def test_cli_errors(self):
        for data, args in (({"W": [[1]], "X": [[1]], "H": [[1]]}, []),
                           ({"W": [[1]], "H": [[1]]}, ["--budget", "-1"]),
                           ({"W": [[1]], "X": [["1 + 1"]]}, []),
                           ({"W": [[1]], "X": [[1]], "X_test": [[0, 0]]}, [])):
            with self.assertRaises(SystemExit) as exc, redirect_stderr(StringIO()):
                report(args, data)
            self.assertEqual(exc.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
