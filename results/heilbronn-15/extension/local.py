"""Generate sparse rational certificates with --generate, verify without SciPy."""

from witnesses import HERE, TARGET, Q, combinations, grid, json


def active(n):
    p = grid(n)
    rows = []
    for i, j, k in combinations(range(n), 3):
        x, y = p[i]
        u, v = p[j]
        a, b = p[k]
        area = ((u - x) * (b - y) - (a - x) * (v - y)) / 2
        if abs(area) == TARGET[n]:
            g = [Q(0)] * (2 * n)
            for s, t, r in [(i, j, k), (j, k, i), (k, i, j)]:
                g[2 * s] = (p[t][1] - p[r][1]) / 2
                g[2 * s + 1] = (p[r][0] - p[t][0]) / 2
            rows.append(g if area > 0 else [-x for x in g])
    nt = len(rows)
    for i, x in enumerate(z for pt in p for z in pt):
        if x in (0, 1):
            g = [Q(0)] * (2 * n)
            g[i] = 1 - 2 * x
            rows.append(g)
    return rows, nt


def recover(rows, indices, target):
    # Solve the rectangular system on the LP support over the rationals.
    a = [[rows[i][j] for i in indices] + [v] for j, v in enumerate(target)]
    for j in range(len(indices)):
        pivot = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return {str(k): str(a[j][-1]) for j, k in enumerate(indices)}


def solve(n, generate=False):
    rows, nt = active(n)
    targets = [
        [Q(s * int(i == j)) for i in range(2 * n)]
        for j in range(2 * n)
        for s in (-1, 1)
    ]
    path = HERE / f"weights{n}.json"
    if generate:
        import numpy as np
        from scipy.optimize import linprog

        out = []
        for t in targets:
            lp = linprog(
                [int(i < nt) for i in range(len(rows))],
                A_eq=np.array(rows, float).T,
                b_eq=np.array(t, float),
                method="highs-ds",
            )
            if not lp.success:
                raise ValueError(lp.message)
            out.append(recover(rows, np.flatnonzero(lp.x > 1e-10), t))
        path.write_text(json.dumps(out, indent=1) + "\n")
    data = json.loads(path.read_text())
    mass = 0
    for target, weights in zip(targets, data, strict=True):
        w = [Q(weights.get(str(i), "0")) for i in range(len(rows))]
        assert min(w) >= 0 and len(weights) == sum(x > 0 for x in w)
        assert [sum(x * y for x, y in zip(w, col)) for col in zip(*rows)] == target
        mass = max(mass, sum(w[:nt]))
    radius = 1 / (2 * mass)
    assert TARGET[n] > 2 * radius + 2 * radius**2
    print(
        n,
        nt,
        "tight, max triangle weight",
        mass,
        "strict radius",
        radius,
        float(radius),
    )


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("enable assertions")
    for size in (15, 16):
        solve(size, "--generate" in sys.argv)
