"""Direct check of the shipped rational algorithm on eight intermediate maps.

The local objective predicts individual kernel contributions. Evaluation
also measures the actual downstream classifier after reassembling the CNN.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from sympy import Matrix, Rational

from lattice_filtration_equations.neural_pruning import compare, hierarchy, refit
from experiment import N, conv_pool, images, labels, load_model


def exact(A):
    return Matrix([[Rational(*float(x).as_integer_ratio()) for x in row] for row in A])


def moment(model, X):
    H = np.zeros((8, 8))
    for i in range(0, len(X), 64):
        z = conv_pool(X[i:i+64], model.k1, model.b1, 2)
        A = z.transpose(0, 2, 3, 1).reshape(-1, 8)
        H += A.T @ A
    return H/(len(X)*196)


def run(root):
    net, _ = load_model(root)
    W = net.k2.transpose(0, 2, 3, 1).reshape(400, 8)
    H = moment(net, images(root, True)[:N]/255.)
    a, b = exact(W), exact(H)
    path = hierarchy(a, b)
    opt = compare(a, b)
    frozen = {}
    choices = {}
    for r in range(1, 8):
        choices[r] = {}
        for name, deleted in (("flag", opt[r].flag.deleted), ("guard", path.order[:r]),
                              ("score", opt[r].scores.deleted), ("oracle", opt[r].oracle.deleted)):
            ids = tuple(sorted(deleted))
            choices[r][name] = ids
            if ids not in frozen:
                M, loss = refit(a, b, ids)
                frozen[ids] = np.asarray(M, dtype=float), float(loss)
            if name == "guard" and frozen[ids][1] != float(path.loss[r]):
                raise ArithmeticError("Inconsistent exact paths")
    X = images(root, False)/255.
    y = labels(root)
    Ht = moment(net, X)
    baseline = net.features(X) @ net.W + net.bias
    result = {}
    for ids, (M, loss) in frozen.items():
        keep = sorted(set(range(8))-set(ids))
        k = M.reshape(16, 5, 5, 8).transpose(0, 3, 1, 2)[:, keep]
        logits = net.features(X, (k, keep)) @ net.W + net.bias
        result[ids] = dict(deleted=ids, train=loss, local=float(np.sum(((W-M)@Ht)*(W-M))),
                           loss=float(np.sum((logits-baseline)**2)/len(X)),
                           correct=int(np.sum(logits.argmax(axis=1) == y)))
    return dict(flag=path.proposal.order, stages=path.proposal.stages,
                score=path.proposal.score_order, guard=path.order,
                rows={r: {k: result[d] for k, d in cells.items()} for r, cells in choices.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--out", type=Path, default=Path("scalar.json"))
    args = parser.parse_args()
    args.out.write_text(json.dumps(run(args.data), indent=1, allow_nan=False)+"\n", encoding="utf-8")
