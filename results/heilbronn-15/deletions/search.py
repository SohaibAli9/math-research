"""Deterministic deletion sweep followed by relocation across orientation cells."""

import numpy as np
from scipy.optimize import minimize

from verify import HERE, SCALE, TRIPLES, combinations, json, score

I, J, K = np.array(TRIPLES).T
rng = np.random.default_rng(2026121402)


def det(p):
    u, v = p[J] - p[I], p[K] - p[I]
    return u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0]


def polish(p):
    start = np.sign(det(p))
    x = np.r_[p.ravel(), 0.0]
    active = np.argsort(np.abs(det(p)))[:58]
    for _ in range(7):
        a, b, c = I[active], J[active], K[active]
        w = start[active]
        idx = np.arange(len(active))

        def jac(z, a=a, b=b, c=c, idx=idx, w=w):
            q = z[:-1].reshape(16, 2)
            out = np.zeros((len(a), 33))
            for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
                out[idx, 2 * i] = w * (q[j, 1] - q[k, 1])
                out[idx, 2 * i + 1] = w * (q[k, 0] - q[j, 0])
            out[:, -1] = -1
            return out

        res = minimize(
            lambda z: -z[-1],
            x,
            method="SLSQP",
            jac=lambda z: np.r_[np.zeros(32), -1.0],
            bounds=[(0.0, 1.0)] * 33,
            constraints={
                "type": "ineq",
                "fun": lambda z, w=w, active=active: (
                    w * det(z[:-1].reshape(16, 2))[active] - z[-1]
                ),
                "jac": jac,
            },
            options={"maxiter": 55, "ftol": 1e-12},
        )
        x = res.x
        y = x[:-1].reshape(16, 2)
        if not np.all(np.isfinite(y)):
            return p
        missing = np.flatnonzero(start * det(y) < x[-1] - 1e-10)
        if not len(missing):
            return y
        active = np.union1d(active, missing)
    return y


def relocate(p):
    y = p.copy()
    for i in rng.choice(16, size=int(rng.integers(1, 4)), replace=False):
        trials = rng.random((192, 2))
        trials[:64, rng.integers(2)] = np.arange(64) % 2
        q = np.delete(y, i, axis=0)
        a, b = np.triu_indices(15, 1)
        u = q[b] - q[a]
        d = trials[:, None] - q[a]
        gaps = np.abs(u[:, 0] * d[:, :, 1] - u[:, 1] * d[:, :, 0])
        ranks = np.argsort(np.min(gaps, axis=1))
        for j in ranks[::-1]:
            if np.linalg.norm(trials[j] - y[i]) > 0.14 and gaps[j].min() > 1e-7:
                y[i] = trials[j]
                break
    return y


def main():
    rows = []

    def add(p, **info):
        candidates = []
        for q in (p, polish(p)):
            grid = np.rint(q * SCALE).astype(np.int64).tolist()
            candidates.append((score(grid), grid))
        v, g = max(candidates)
        rows.append(dict(info, value=v, points=g))

    for n in (17, 18, 19):
        pts = np.loadtxt(HERE / f"n{n}.txt")
        assert pts.shape == (n, 2)
        for t in combinations(range(n), n - 16):
            add(np.delete(pts, t, axis=0), source=n, removed=t)
        print(n, len(rows), max(r["value"] for r in rows) / 2e30, flush=True)
    for gen in range(20):
        elite = sorted(range(len(rows)), key=lambda i: -rows[i]["value"])[:40]
        for _ in range(24):
            i = elite[int(len(elite) * rng.random() ** 2)]
            add(relocate(np.array(rows[i]["points"]) / SCALE), parent=i, generation=gen)
    text = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)
    (HERE / "runs.jsonl").write_text(text)


if __name__ == "__main__":
    main()
