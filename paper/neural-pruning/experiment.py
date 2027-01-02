"""Held-out channel pruning of the frozen ONNX Model Zoo MNIST-8 CNN.

Offline by default. See README for the pinned files. NumPy only for the
grouped experiment. The optional scalar check calls the exact library.
"""
import argparse
from dataclasses import dataclass
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import struct
import tarfile
import time

import numpy as np


DIGEST = {
    "mnist-8.onnx": "2f06e72de813a8635c9bc0397ac447a601bdbfa7df4bebc278723b958831c9bf",
    "sample.tar.gz": "2f47e338faddbb30488abd83e8179ce44882de465165bb3a5b2640719f64f70c",
    "train-images-idx3-ubyte.gz": "440fcabf73cc546fa21475e81ea370265605f56be210a4024d2ca8f203523609",
    "t10k-images-idx3-ubyte.gz": "8d422c7b0a1c1c79245a5bcf07fe86e33eeafee792b84584aec276f5a2dbc4e6",
    "t10k-labels-idx1-ubyte.gz": "f7ae60f92e00ec6debd23a6088c31dbd2371eca3ffa0defaefb259924204aec6",
}
N, FOLDS, GROUPS, WIDTH = 4096, 5, 16, 16
METHODS = ("flag", "guard", "score", "magnitude", "unrefitted", "greedy")


def checked(root, name):
    path = root / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST[name]:
        raise ValueError(f"Incorrect SHA-256 for {name}")
    return path


def images(root, train):
    name = "train" if train else "t10k"
    with gzip.open(checked(root, name + "-images-idx3-ubyte.gz")) as stream:
        if struct.unpack(">4I", stream.read(16)) != (2051, 60000 if train else 10000, 28, 28):
            raise ValueError("IDX image header")
        n = FOLDS * N if train else 10000
        return np.frombuffer(stream.read(n*784), "u1").reshape(n, 1, 28, 28)


def labels(root):
    with gzip.open(checked(root, "t10k-labels-idx1-ubyte.gz")) as stream:
        if struct.unpack(">2I", stream.read(8)) != (2049, 10000):
            raise ValueError("IDX label header")
        return np.frombuffer(stream.read(), "u1").reshape(10000)


def conv_pool(x, weights, bias, stride):
    """NCHW, 5x5 SAME_UPPER cross-correlation, ReLU, valid square max pool."""
    n, _, h, w = x.shape
    p, q = h//stride, w//stride
    views = np.lib.stride_tricks.sliding_window_view(
        np.pad(x, ((0, 0), (0, 0), (2, 2), (2, 2))), (5, 5), axis=(2, 3))
    columns = views.transpose(0, 2, 3, 1, 4, 5).reshape(n*h*w, -1)
    y = columns @ weights.reshape(len(weights), -1).T
    y = np.maximum(0, y + bias).reshape(n, h, w, -1)[:, :p*stride, :q*stride]
    return y.reshape(n, p, stride, q, stride, -1).max(axis=(2, 4)).transpose(0, 3, 1, 2)


@dataclass
class Model:
    k1: np.ndarray
    b1: np.ndarray
    k2: np.ndarray
    b2: np.ndarray
    W: np.ndarray
    bias: np.ndarray

    def features(self, x, middle=None):
        k, idx = (self.k2, slice(None)) if middle is None else middle
        result = []
        for i in range(0, len(x), 64):
            z = conv_pool(x[i:i+64], self.k1, self.b1, 2)
            result.append(conv_pool(z[:, idx], k, self.b2, 3).reshape(len(z), -1))
        return np.concatenate(result)

    def verify_slice(self, images, keep, fitted):
        """Physically remove filters and classifier rows for a small batch."""
        pool = conv_pool(images, self.k1, self.b1, 2)
        small = conv_pool(pool, self.k2[keep], self.b2[keep], 3)
        return small.reshape(len(pool), -1) @ fitted + self.bias


def load_model(root):
    # Fixed offsets of the packed float_data fields of these six TensorProtos.
    # Reject every other artifact before interpreting bytes. No protobuf runtime.
    raw = checked(root, "mnist-8.onnx").read_bytes()
    def read(offset, *shape):
        return np.frombuffer(raw, "<f4", int(np.prod(shape)), offset).reshape(shape).astype(float)
    net = Model(read(24463, 8, 1, 5, 5), read(25287, 8),
                read(11634, 16, 8, 5, 5), read(25343, 16),
                read(1364, 256, 10), read(25517, 10))
    with tarfile.open(checked(root, "sample.tar.gz"), "r:gz") as archive:
        def entry(name):
            return archive.extractfile("model/" + name).read()
        if entry("model.onnx") != raw:
            raise ValueError("Archive model mismatch")
        x = np.frombuffer(entry("test_data_set_0/input_0.pb"), "<f4", 784, 21)
        y = np.frombuffer(entry("test_data_set_0/output_0.pb"), "<f4", 10, 26)
    pred = net.features(x.astype(float).reshape(1, 1, 28, 28))[0] @ net.W + net.bias
    np.testing.assert_allclose(pred, y, rtol=2e-5, atol=2e-5)
    return net, float(abs(pred - y).max())


def indices(groups, width):
    return (np.asarray(groups, dtype=int)[:, None]*width + np.arange(width)).ravel()


def lower_hull(minima):
    # Entries are (half log determinant, sorted group tuple).
    hull = []
    for r, (cost, ids) in enumerate(minima):
        while len(hull) >= 2:
            a, b = hull[-2:]
            if (minima[b][0]-minima[a][0])*(r-b) < (cost-minima[b][0])*(b-a):
                break
            hull.pop()
        hull.append(r)
    order = []
    for a, b in zip(hull, hull[1:]):
        if not set(minima[a][1]) < set(minima[b][1]):
            raise ArithmeticError("Non-nested exposed witnesses")
        order.extend(sorted(set(minima[b][1])-set(minima[a][1])))
    # Independent strict chord test and numerical margin diagnostics.
    margins = {r: min(((b-r)*minima[a][0]+(r-a)*minima[b][0])/(b-a)-minima[r][0]
                      for a in range(r) for b in range(r+1, len(minima)))
               for r in range(1, len(minima)-1)}
    if [r for r, v in margins.items() if v > 0] != hull[1:-1]:
        raise ArithmeticError("Hull disagrees with all-chords test")
    return order, hull, min(map(abs, margins.values()), default=None)


def group_flag(H, W, width):
    n = len(H)//width
    D = np.linalg.norm(W, axis=1)
    G = D[:, None]*H*D
    best, gaps = [(0., ())], []
    for r in range(1, n+1):
        leader = runner = (float("inf"), ())
        for ids in combinations(range(n), r):
            ix = indices(ids, width)
            L = np.linalg.cholesky(G[np.ix_(ix, ix)])
            candidate = (float(np.log(np.diag(L)).sum()), ids)
            if candidate < leader:
                runner, leader = leader, candidate
            elif candidate < runner:
                runner = candidate
        if r < n:
            gaps.append(runner[0]-leader[0])
        best.append(leader)
    order, ranks, margin = lower_hull(best)
    return order, {"profile": best, "ranks": ranks, "chord_margin": margin,
                   "min_runner_up_gap": min(gaps, default=None)}


def group_fit(H, W, deleted, width):
    """Solve the normal equations. Return retained groups, weights and loss."""
    keep = [i for i in range(len(H)//width) if i not in deleted]
    ix = indices(keep, width)
    coeff = np.linalg.solve(H[np.ix_(ix, ix)], H[ix] @ W)
    error = W.copy()
    error[ix] -= coeff
    return keep, coeff, float(np.sum(error * (H @ error)))


def sweep(H, weight_gram, order, width):
    """All optimal losses without fitting coefficients, by reverse elimination."""
    ix = indices(order, width)
    remainder = H[np.ix_(ix, ix)]
    gram = weight_gram[np.ix_(ix, ix)]
    losses = [0.] * (len(order)+1)
    for j in range(len(ix), 0, -1):
        # The suffix already eliminated is the predictor set.
        if j % width == 0:
            losses[j//width] = float(np.sum(gram[:j, :j] * remainder))
        p = j-1
        remainder = (remainder[:p, :p] -
                     np.outer(remainder[:p, p], remainder[p, :p]) / remainder[p, p])
    return losses


def design_comparison(H, test_moment):
    """Post-fit diagnostic for Theorem 6 (conditional transfer), v1 p. 8. No certified roundoff bounds."""
    L = np.linalg.cholesky(H)
    left = np.linalg.solve(L, test_moment)
    relative = np.linalg.solve(L, left.T).T
    spectrum = np.linalg.eigvalsh((relative + relative.T)/2)
    lo, hi = float(spectrum[0]), float(spectrum[-1])
    return dict(lower=lo, upper=hi, factor=hi/lo if lo > 0 else None)


def splice(flag, score, loss):
    order = []
    cuts = []
    for r in range(1, len(flag)+1):
        if set(flag[:r]) == set(score[:r]):
            a = len(order)
            # Same endpoint loss is looked up once per set in loss().
            ok = all(loss(flag[:j]) <= loss(score[:j]) for j in range(a+1, r+1))
            order.extend((flag if ok else score)[a:r])
            cuts.append([a, r, ok])
    if len(order) != len(flag) or set(order) != set(flag):
        raise ArithmeticError("Invalid splice")
    for r in range(1, len(flag)+1):
        if loss(order[:r]) > loss(score[:r]):
            raise ArithmeticError("Calibration guard failed")
    return order, cuts


def schedule(Z, W, width):
    n = len(W)//width
    H = Z.T @ Z / len(Z)
    zero_features = np.flatnonzero(~Z.any(axis=0)).tolist()
    design_rank = int(np.linalg.matrix_rank(Z))
    ridge = float(1e-4 * np.trace(H)/len(H))
    H += ridge*np.eye(len(H))
    cache = {(): 0.}
    def loss(a):
        key = tuple(sorted(a))
        if key not in cache:
            cache[key] = group_fit(H, W, key, width)[2]
        return cache[key]
    start = time.perf_counter()
    flag, log = group_flag(H, W, width)
    total = time.perf_counter()-start
    group = [indices([i], width) for i in range(n)]
    singleton = [loss([i]) for i in range(n)]
    # Independent inverse-block expression, using the same damped metric.
    P = np.linalg.inv(H)
    check = [np.sum(W[idx]*np.linalg.solve(P[np.ix_(idx, idx)], W[idx])) for idx in group]
    np.testing.assert_allclose(check, singleton, rtol=2e-8, atol=1e-10)
    score = sorted(range(n), key=singleton.__getitem__)
    guard, cuts = splice(flag, score, loss)
    magnitude = sorted(range(n), key=lambda i: np.sum(W[group[i]]**2))
    def nofit(i):
        ix = group[i]
        return np.sum(W[ix]*(H[np.ix_(ix, ix)] @ W[ix]))
    unrefitted = sorted(range(n), key=nofit)
    greedy = []
    for _ in range(n):
        greedy.append(min((i for i in range(n) if i not in greedy), key=lambda i: loss(greedy+[i])))
    paths = dict(zip(METHODS, [flag, guard, score, magnitude, unrefitted, greedy]))
    log.update(design_rank=design_rank, zero_features=zero_features,
               ridge=ridge, condition=float(np.linalg.cond(H)), orders=paths, segments=cuts,
               singletons=singleton, guard_source="full regularized training moment")
    fits = {}
    weight_gram = W @ W.T
    for method, order in paths.items():
        path_losses = sweep(H, weight_gram, order, width)
        for r in range(n+1):
            ids = order[:r]
            keep, coeff, train_loss = group_fit(H, W, ids, width)
            np.testing.assert_allclose(path_losses[r], train_loss, atol=1e-9, rtol=1e-9)
            E = W.copy()
            E[indices(keep, width)] -= coeff
            residual = Z @ E
            # Recompute the objective directly on augmented samples.
            raw = float(np.sum(residual**2)/len(Z))
            np.testing.assert_allclose(raw + ridge*np.sum(E*E), train_loss, atol=1e-9, rtol=1e-9)
            fits[method, r] = (keep, coeff, train_loss, raw)
    return fits, log, total, H


def paired(a):
    """Mean over images, SD across calibration folds and SE across paired images."""
    return dict(mean=float(a.mean()), fold_sd=float(a.mean(1).std(ddof=1)),
                image_se=float(a.mean(0).std(ddof=1)/np.sqrt(a.shape[1])))


def evaluate(net, data, y, plans, moments):
    X = net.features(data)
    original = X @ net.W + net.bias
    ref = original.argmax(axis=1)
    test_moment = X.T @ X / len(X)
    summary = {"original_correct": int((ref == y).sum()), "test_n": len(y),
               "design_comparison": [design_comparison(H, test_moment) for H in moments],
               "original_energy": float((original**2).sum()/len(y)), "budgets": []}
    for r in range(GROUPS+1):
        out = {}
        values = {}
        for method in METHODS:
            results = []
            training = []
            for fit in plans:
                keep, fitted, loss, raw = fit[method, r]
                pred = X[:, indices(keep, WIDTH)] @ fitted + net.bias
                if keep:
                    direct = net.verify_slice(data[:8], keep, fitted)
                    np.testing.assert_allclose(pred[:8], direct, rtol=1e-10, atol=1e-10)
                arg = pred.argmax(axis=1)
                results.append(np.stack([np.sum((pred-original)**2, axis=1),
                                         100.*(arg == y), 100.*(arg != ref)]))
                training.append([loss, raw])
            block = np.array(results)
            values[method] = block
            stats = {key: paired(block[:, j]) for j, key in enumerate(("loss", "accuracy", "disagree"))}
            stats.update(train=np.mean(training, axis=0).tolist(),
                         by_fold=block.mean(axis=2).tolist(), train_by_fold=training)
            out[method] = stats
        for method in METHODS:
            delta = values[method] - values["score"]
            out[method]["minus_score"] = {key: paired(delta[:, j])
                                          for j, key in enumerate(("loss", "accuracy"))}
        summary["budgets"].append(out)
    return summary


def run(root):
    net, sample_error = load_model(root)
    train = images(root, True)
    plans, logs, moments = [], [], []
    for i, batch in enumerate(np.split(train, FOLDS)):
        Z = net.features(batch/255.)
        fit, log, elapsed, H = schedule(Z, net.W, WIDTH)
        moments.append(H)
        plans.append(fit)
        logs.append(log)
        print(f"Calibration {i}  flag search {elapsed:.2f} s  ranks {log['ranks']}", flush=True)
    # First access to official test images and labels, after all models are fixed.
    report = evaluate(net, images(root, False)/255., labels(root), plans, moments)
    report.update(calibrations=logs, reference_max_error=sample_error, hashes=DIGEST,
                  calibration_n=N, folds=FOLDS, width=WIDTH, methods=METHODS)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--out", type=Path, default=Path("results.json"))
    args = parser.parse_args()
    result = run(args.data)
    args.out.write_text(json.dumps(result, indent=1, allow_nan=False)+"\n", encoding="utf-8")
    print("Uncompressed correct", result["original_correct"], "of", result["test_n"])
