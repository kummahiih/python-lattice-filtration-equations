"""CCXXVIII. Exact coordinate filtration and refitting for small rational layers.

A connected component of width n takes O(n² 2^n) scalar operations for
the principal-minor traversal. The default width guard is per component.
No logarithms, symbolic parsing, or floating-point slope comparisons.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key
import json

from sympy import ImmutableMatrix, MatrixBase, Rational, zeros

from ._rational import native_rational


@dataclass(frozen=True)
class Plan:
    """Original input labels. Stages include the empty and complete deletions."""
    stages: tuple[tuple[int, ...], ...]
    order: tuple[int, ...]
    score_order: tuple[int, ...]


@dataclass(frozen=True, order=True)
class Choice:
    loss: Rational
    deleted: tuple[int, ...]


@dataclass(frozen=True)
class Comparison:
    budget: int
    flag: Choice
    scores: Choice
    oracle: Choice

    @property
    def best_of_two(self):
        """One fixed-budget decision. These choices need not be nested."""
        return min(self.flag, self.scores)


def _matrix(rows):
    if isinstance(rows, MatrixBase):
        rows = rows.tolist()
    if not isinstance(rows, (tuple, list)) or not rows:
        raise ValueError("Expected a nonempty matrix")
    if any(not isinstance(row, (tuple, list)) or not row for row in rows):
        raise ValueError("Expected nonempty matrix rows")
    if any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("Expected rectangular input")
    if any(type(x) not in (int, Fraction) and not isinstance(x, Rational)
           for row in rows for x in row):
        raise ValueError("Use exact integers or rationals")
    return ImmutableMatrix([list(map(native_rational, row)) for row in rows])


def _layer(W, H):
    W, H = _matrix(W), _matrix(H)
    if H.shape != (W.cols, W.cols) or H != H.T:
        raise ValueError("Expected a symmetric second moment matching W")
    active = tuple(i for i in range(W.cols) if any(W[:, i]))
    if not active:
        raise ValueError("No nonzero columns")
    return W, H, active


def _components(H, active):
    unseen = set(active)
    for i in active:
        if i not in unseen:
            continue
        unseen.remove(i)
        block = [i]
        for j in block:
            linked = [k for k in unseen if H[j, k]]
            unseen.difference_update(linked)
            block.extend(linked)
        yield tuple(sorted(block))


def _positive(H, active):
    for block in _components(H, active):
        if H.extract(block, block).is_positive_definite is not True:
            raise ValueError("The second moment must be positive definite")


def refit(W, H, deleted):
    """Return full-width refitted weights and exact squared output error.

    Zero columns are outside the pool of regressors. At deployment use
    only the active retained columns and their corresponding inputs.
    """
    W, H, active = _layer(W, H)
    _positive(H, active)
    deleted = tuple(deleted)
    if (any(type(i) is not int or i not in active for i in deleted)
            or len(set(deleted)) != len(deleted)):
        raise ValueError("Use distinct active column indices")
    fitted = zeros(*W.shape)
    for block in _components(H, active):
        keep = [i for i in block if i not in deleted]
        if keep:
            rhs = W[:, list(block)] * H.extract(block, keep)
            coeff = rhs * H.extract(keep, keep).inv()
            for j, i in enumerate(keep):
                fitted[:, i] = coeff[:, j]
    error = W - fitted
    return fitted.as_immutable(), (error * H * error.T).trace()


def _slope(x, y):
    """Compare log(x[0])/x[1] and log(y[0])/y[1] by cross powers."""
    u, v = x[0] ** y[1], y[0] ** x[1]
    return 0 if u == v else (-1 if u < v else 1)


def _edge(p, q):
    return q[0] / p[0], len(q[1]) - len(p[1])


def _hull(points):
    hull = []
    for q in points:
        while len(hull) >= 2 and _slope(_edge(*hull[-2:]), _edge(hull[-1], q)) >= 0:
            hull.pop()
        hull.append(q)
    for p, q in zip(hull, hull[1:]):
        yield (*_edge(p, q), tuple(sorted(set(q[1]) - set(p[1]))))


def _profile(W, H, block, benchmark):
    """Visit each possible retained subset A exactly once.

    S is the input moment on the remaining labels conditioned linearly
    on A. The volume recorded at A is det(G_A), but the corresponding
    refitted loss is indexed by the COMPLEMENT of A.
    """
    n = len(block)
    points = [None] * (n + 1)
    losses = {}
    cols = W[:, list(block)]
    gram = cols.T * cols
    norms = {i: gram[j, j] for j, i in enumerate(block)}
    if benchmark:
        output = {(i, j): gram[r, c] for r, i in enumerate(block)
                  for c, j in enumerate(block)}
    minors = {}

    def visit(A, rest, S, volume):
        r = len(A)
        if points[r] is None or volume < points[r][0]:
            points[r] = (volume, A)
        if r >= n - 1:
            minors[rest] = volume
        if benchmark:
            losses[rest] = sum((S[j][k] * output[i, t]
                                for j, i in enumerate(rest)
                                for k, t in enumerate(rest)), Rational(0))
        for j, i in enumerate(rest):
            if A and i <= A[-1]:
                continue
            pivot = S[j][j]
            remaining = tuple(k for k in range(len(rest)) if k != j)
            reduced = [[S[k][l] - S[k][j] * S[j][l] / pivot
                        for l in remaining] for k in remaining]
            visit(A + (i,), rest[:j] + rest[j+1:], reduced, volume * pivot * norms[i])

    visit((), block, H.extract(block, block).tolist(), Rational(1))
    scores = {i: minors[()] / minors[i,] for i in block}
    return _hull(points), scores, losses


def _analyse(W, H, max_block, benchmark):
    W, H, active = _layer(W, H)
    if type(max_block) is not int or max_block < 1:
        raise ValueError("Use a positive integer component limit")
    blocks = list(_components(H, active))
    if any(len(block) > max_block for block in blocks):
        raise ValueError("Connected block exceeds max_block for exact enumeration")
    _positive(H, active)
    scores, edges, tables = {}, [], []
    for block in blocks:
        local, individual, losses = _profile(W, H, block, benchmark)
        edges.extend(local)
        scores.update(individual)
        if benchmark:
            tables.append((block, losses))
    # Additive log determinants let all components share the same price.
    edges.sort(key=cmp_to_key(_slope))
    groups = []
    for j, edge in enumerate(edges):
        if not j or _slope(edges[j-1], edge):
            groups.append([])
        groups[-1].extend(edge[2])
    stages, order = [()], []
    for group in groups:
        order.extend(sorted(group))
        stages.append(tuple(sorted(order)))
    return Plan(tuple(stages), tuple(order),
                tuple(sorted(active, key=lambda i: (scores[i], i)))), tables


def plan(W, H, *, max_block=12):
    """Compute the coordinate stages and the two nested deletion orders.

    Ties within one canonical edge or one individual score use input
    index order. This calculation never optimizes the joint output loss.
    """
    return _analyse(W, H, max_block, False)[0]


def _oracle(tables):
    # Min-plus convolution of exact local optima, retaining witnesses.
    best = [Choice(Rational(0), ())]
    for block, table in tables:
        local = [None] * (len(block) + 1)
        for deletion, value in table.items():
            r = len(deletion)
            candidate = Choice(value, deletion)
            if local[r] is None or candidate < local[r]:
                local[r] = candidate
        merged = [None] * (len(best) + len(block))
        for j, x in enumerate(best):
            for k, y in enumerate(local):
                candidate = Choice(x.loss + y.loss, tuple(sorted(x.deleted + y.deleted)))
                if merged[j+k] is None or candidate < merged[j+k]:
                    merged[j+k] = candidate
        best = merged
    return best


def _comparisons(policy, tables):
    def evaluate(order, r):
        R = set(order[:r])
        loss = sum(table[tuple(i for i in block if i in R)] for block, table in tables)
        return Choice(loss, tuple(sorted(R)))

    return tuple(Comparison(r, evaluate(policy.order, r), evaluate(policy.score_order, r), best)
                 for r, best in enumerate(_oracle(tables)))


def compare(W, H, *, max_block=12):
    """Benchmark every budget against exact minimum loss, including refits."""
    return _comparisons(*_analyse(W, H, max_block, True))


@dataclass(frozen=True)
class Hierarchy:
    """One nested path, with calibration losses indexed by deletion count."""
    proposal: Plan
    order: tuple[int, ...]
    loss: tuple[Rational, ...]
    flag_loss: tuple[Rational, ...]
    score_loss: tuple[Rational, ...]


def _path(W, H, order):
    """Schur elimination from the end conditions each prefix on its suffix."""
    cols = W[:, list(order)]
    gram = (cols.T * cols).tolist()
    S = H.extract(order, order).tolist()
    losses = [Rational(0)] * (len(order) + 1)
    for r in range(len(order), 0, -1):
        losses[r] = sum(S[i][j] * gram[i][j] for i in range(r) for j in range(r))
        p = S[-1][-1]
        S = [[S[i][j] - S[i][-1]*S[-1][j]/p for j in range(r-1)] for i in range(r-1)]
    return tuple(losses)


def _guard(W, H, proposal):
    flag, scores = proposal.order, proposal.score_order
    f, s = _path(W, H, flag), _path(W, H, scores)
    order, loss = [], [Rational(0)]
    left, right = set(), set()
    for r, (i, j) in enumerate(zip(flag, scores), 1):
        left.add(i)
        right.add(j)
        if left == right:
            start = len(order)
            use_flag = all(f[k] <= s[k] for k in range(start+1, r+1))
            order.extend((flag if use_flag else scores)[start:r])
            loss.extend((f if use_flag else s)[start+1:r+1])
    return Hierarchy(proposal, tuple(order), tuple(loss), f, s)


def hierarchy(W, H, *, max_block=12, group_size=None):
    """Guard the flag against individual scoring at every budget.

    Optional consecutive groups give a block-diagonal proposal only.
    The scores, acceptance test and refits always use the supplied full H.
    This algorithm never computes the optimal subset table.
    """
    W, H, active = _layer(W, H)
    if group_size is None:
        proposal = plan(W, H, max_block=max_block)
    else:
        if type(group_size) is not int or group_size < 1:
            raise ValueError("Use a positive integer group size")
        _positive(H, active)
        group = {i: j // group_size for j, i in enumerate(active)}
        proxy = ImmutableMatrix(H.rows, H.cols,
                                lambda i, j: H[i, j] if group.get(i) == group.get(j) else 0)
        local = plan(W, proxy, max_block=max_block)
        precision = H.extract(active, active).inv()
        scores = {i: W[:, i].dot(W[:, i])/precision[j, j] for j, i in enumerate(active)}
        proposal = Plan(local.stages, local.order, tuple(sorted(active, key=lambda i: (scores[i], i))))
    return _guard(W, H, proposal)


def _read_layer(path):
    if path is None:
        from .neural_fixture import walsh_layer
        W, H = walsh_layer()
        return W, H, None
    with open(path, encoding="utf-8") as file:
        data = json.load(file, parse_float=Fraction)
    if (not isinstance(data, dict) or "W" not in data or ("X" in data) == ("H" in data)
            or set(data) - {"W", "H", "X", "X_test"}):
        raise ValueError("Supply W and exactly one of H or X, optionally X_test")
    W = _matrix(data["W"])
    if "X" in data:
        X = _matrix(data["X"])
        H = X.T * X / X.rows
    else:
        H = _matrix(data["H"])
    test = _matrix(data["X_test"]) if "X_test" in data else None
    if test is not None and test.cols != W.cols:
        raise ValueError("Expected one column per input channel in X_test")
    return W, H, test


def _report(W, H, test, args):
    if args.no_oracle or args.group_size is not None:
        path = hierarchy(W, H, max_block=args.max_block, group_size=args.group_size)
        oracle = None
    else:
        proposal, tables = _analyse(W, H, args.max_block, True)
        path = _guard(W, H, proposal)
        oracle = _oracle(tables)
    plan = path.proposal
    budgets = range(len(path.order)+1)
    if args.budget is not None:
        if args.budget not in budgets:
            raise ValueError("Budget outside the active deletion range")
        budgets = [args.budget]

    def record(choice):
        out = {"deleted": choice.deleted, "loss": str(choice.loss)}
        if test is not None or args.budget is not None:
            fitted, value = refit(W, H, choice.deleted)
            if value != choice.loss:
                raise ArithmeticError("Refit and predicted distortion disagree")
            if test is not None:
                residual = (W - fitted) * test.T
                out["test_loss"] = str(sum(v*v for v in residual) / test.rows)
            if args.budget is not None:
                keep = sorted(set(path.order) - set(choice.deleted))
                out["keep"] = keep
                out["weights"] = [[str(fitted[i, j]) for j in keep] for i in range(W.rows)]
        return out

    results = []
    for r in budgets:
        row = {"budget": r}
        flag = Choice(path.flag_loss[r], tuple(sorted(plan.order[:r])))
        scores = Choice(path.score_loss[r], tuple(sorted(plan.score_order[:r])))
        row["flag"] = record(flag)
        row["scores"] = record(scores)
        row["guarded"] = record(Choice(path.loss[r], tuple(sorted(path.order[:r]))))
        if args.budget is not None:
            # Match Comparison.best_of_two even at ties. Never use X_test.
            row["best_of_two"] = row["flag"] if flag <= scores else row["scores"]
        if oracle is not None:
            row["oracle"] = record(oracle[r])
        results.append(row)
    return {"group_size": args.group_size, "stages": plan.stages, "guarded_order": path.order,
            "results": results}


def main(argv=None):
    parser = argparse.ArgumentParser(description="Exact layer pruning benchmark for CCXXVIII")
    parser.add_argument("layer", nargs="?", help="JSON with W, either X or H, and optional X_test. "
                        "Default is the two-block Walsh example.")
    parser.add_argument("--budget", type=int, help="Delete this many channels and emit refitted weights")
    parser.add_argument("--max-block", type=int, default=12, help="Enumeration width limit (default 12)")
    parser.add_argument("--no-oracle", action="store_true", help="Skip optimal subset benchmarking")
    parser.add_argument("--group-size", type=int, help="Limit proposal to consecutive groups, skip oracle")
    args = parser.parse_args(argv)
    try:
        report = _report(*_read_layer(args.layer), args)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(report))


if __name__ == "__main__":
    main()
