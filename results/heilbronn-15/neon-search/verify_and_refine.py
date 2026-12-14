"""Exact rational verifier, LP unit test, and high-precision Newton/SLP refiner.

No floating-point round trip is used when verifying saved JSON coordinates:
all decimal literals are parsed directly into fractions.Fraction.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog

HEILBRONN_DIR = Path(__file__).resolve().parents[1]
N15_FULL_TXT = HEILBRONN_DIR / "inputs" / "points.txt"
N16_JSON = HEILBRONN_DIR / "inputs" / "config_n16.json"
TARGET_N16 = Q(7, 341)


def load_n15_reference() -> tuple[list[list[Q]], Q]:
    pts = [
        [Q(tok) for tok in line.split()]
        for line in N15_FULL_TXT.read_text().splitlines()
        if line.strip() and not line.startswith("#")
    ]
    val, _ = exact_min_area(pts, expected_n=15)
    return pts, val


def exact_min_area(points: list[list[Q]], expected_n: int | None = None) -> tuple[Q, tuple[int, int, int]]:
    n = len(points)
    if expected_n is not None and n != expected_n:
        raise ValueError(f"Expected {expected_n} points, got {n}")
    if any(len(row) != 2 for row in points):
        raise ValueError("Each point must have 2 coordinates")
    exact_pts: list[tuple[Q, Q]] = []
    for row in points:
        x, y = row
        if type(x) not in (int, Q) or type(y) not in (int, Q):
            raise TypeError(f"Non-exact coordinate type: {type(x)}, {type(y)}")
        qx, qy = Q(x), Q(y)
        if not (0 <= qx <= 1 and 0 <= qy <= 1):
            raise ValueError(f"Point out of [0,1]^2: ({qx}, {qy})")
        exact_pts.append((qx, qy))
    if len(set(exact_pts)) != n:
        raise ValueError("Duplicate points detected")

    best_val: Q | None = None
    best_tri: tuple[int, int, int] = (0, 1, 2)
    for i, j, k in combinations(range(n), 3):
        (x1, y1), (x2, y2), (x3, y3) = exact_pts[i], exact_pts[j], exact_pts[k]
        area = abs((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) / 2
        if best_val is None or area < best_val:
            best_val = area
            best_tri = (i, j, k)
    assert best_val is not None
    return best_val, best_tri


def min_d4_distance(p: np.ndarray, q: np.ndarray) -> float:
    """Minimum RMS distance between n-point sets p and q over D4 square symmetries and permutations."""
    best = float("inf")
    for base in (q, q[:, ::-1]):
        for fx in (0.0, 1.0):
            for fy in (0.0, 1.0):
                t = np.column_stack([abs(base[:, 0] - fx), abs(base[:, 1] - fy)])
                cost = ((p[:, None, :] - t[None, :, :]) ** 2).sum(axis=2)
                ii, jj = linear_sum_assignment(cost)
                rms = float(np.sqrt(cost[ii, jj].mean()))
                if rms < best:
                    best = rms
    return best


def test_lp_case(case_path: Path) -> None:
    data = json.loads(case_path.read_text())
    m, V = data["m"], data["V"]
    r = np.array(data["r"], dtype=float)
    G = np.array(data["G"], dtype=float)
    lb = np.array(data["lb"], dtype=float)
    ub = np.array(data["ub"], dtype=float)
    cpp_tau = float(data["tau"])
    cpp_d = np.array(data["d"], dtype=float)

    # Solve with SciPy HiGHS: maximize tau s.t. tau - G d <= r, lb <= d <= ub
    c = np.zeros(V + 1)
    c[0] = -1.0  # minimize -tau
    A_ub = np.hstack([np.ones((m, 1)), -G])
    b_ub = r
    bounds = [(0.0, 1.0)] + [(float(lb[j]), float(ub[j])) for j in range(V)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"HiGHS failed: {res.message}"
    highs_tau = float(res.x[0])

    # Check C++ feasibility and optimality
    lhs = r + G @ cpp_d
    cpp_min_lhs = float(lhs.min())
    gap = abs(cpp_tau - highs_tau)
    feas_err = max(0.0, cpp_tau - cpp_min_lhs)
    bound_err = max(0.0, float((lb - cpp_d).max()), float((cpp_d - ub).max()))
    print(
        f"LP_TEST highs_tau={highs_tau:.15f} cpp_tau={cpp_tau:.15f} "
        f"gap={gap:.3e} feas_err={feas_err:.3e} bound_err={bound_err:.3e}"
    )
    if gap > 1e-10 or feas_err > 1e-10 or bound_err > 1e-12:
        raise SystemExit(f"LP test FAILED: gap={gap}, feas_err={feas_err}, bound_err={bound_err}")
    print("LP_TEST PASSED")


def polish_high_precision(points_float: np.ndarray, steps_slp: int = 25, dps: int = 60) -> tuple[list[list[Q]], Q]:
    """Refine a candidate with HiGHS TR-SLP in float64, then mpmath active-set Newton."""
    n = len(points_float)
    p = np.clip(points_float.astype(float).copy(), 0.0, 1.0)
    tris = np.array(list(combinations(range(n), 3)), dtype=int)
    I, J, K = tris[:, 0], tris[:, 1], tris[:, 2]

    def all_dets(arr: np.ndarray) -> np.ndarray:
        return (arr[J, 0] - arr[I, 0]) * (arr[K, 1] - arr[I, 1]) - (arr[J, 1] - arr[I, 1]) * (arr[K, 0] - arr[I, 0])

    # Stage A: exact HiGHS TR-SLP down to 1e-14
    rho = 1e-3
    for _ in range(steps_slp):
        dets = all_dets(p)
        ad = np.abs(dets)
        cur = float(ad.min())
        act = np.argsort(ad)[: min(96, len(tris))]
        m = len(act)
        G = np.zeros((m, 2 * n))
        s = np.where(dets[act] >= 0, 1.0, -1.0)
        ai, aj, ak = I[act], J[act], K[act]
        rows = np.arange(m)
        G[rows, 2 * ai] = s * (p[aj, 1] - p[ak, 1])
        G[rows, 2 * ai + 1] = s * (p[ak, 0] - p[aj, 0])
        G[rows, 2 * aj] = s * (p[ak, 1] - p[ai, 1])
        G[rows, 2 * aj + 1] = s * (p[ai, 0] - p[ak, 0])
        G[rows, 2 * ak] = s * (p[ai, 1] - p[aj, 1])
        G[rows, 2 * ak + 1] = s * (p[aj, 0] - p[ai, 0])

        r = ad[act] - cur
        flat = p.ravel()
        c = np.zeros(2 * n + 1)
        c[0] = -1.0
        A_ub = np.hstack([np.ones((m, 1)), -G])
        bounds = [(0.0, 6.0 * rho + 1e-6)] + [
            (max(-rho, -float(flat[j])), min(rho, 1.0 - float(flat[j]))) for j in range(2 * n)
        ]
        res = linprog(c, A_ub=A_ub, b_ub=r, bounds=bounds, method="highs")
        if not res.success or res.x[0] < 1e-16:
            rho *= 0.3
            if rho < 1e-14:
                break
            continue
        cand = np.clip((flat + res.x[1:]).reshape(n, 2), 0.0, 1.0)
        new_cur = float(np.abs(all_dets(cand)).min())
        if new_cur > cur:
            p = cand
            if (new_cur - cur) / max(float(res.x[0]), 1e-16) > 0.7:
                rho = min(rho * 1.4, 0.02)
            else:
                rho *= 0.6
        else:
            rho *= 0.4
            if rho < 1e-14:
                break

    # Snap coordinates within 1e-13 of 0 or 1 to exact 0 or 1
    p_exact = [[Q(0) if v <= 1e-13 else (Q(1) if v >= 1.0 - 1e-13 else Q(f"{v:.17g}")) for v in row] for row in p]
    val_exact, _ = exact_min_area(p_exact, expected_n=n)

    # Stage B: optional mpmath Newton on active equal-area equations if well-conditioned
    mp.mp.dps = dps
    dets = all_dets(p)
    ad = np.abs(dets)
    cur_min = float(ad.min())
    tight = np.flatnonzero(ad <= cur_min + 1e-9)
    pin_idx = [j for j, v in enumerate(p.ravel()) if v <= 1e-13 or v >= 1.0 - 1e-13]
    free_idx = [j for j in range(2 * n) if j not in pin_idx]

    # Try least-squares Gauss-Newton on tight triangles if #tight >= len(free_idx) + 1
    if len(tight) >= len(free_idx) + 1 and len(tight) <= 80:
        signs = [1 if dets[t] >= 0 else -1 for t in tight]
        tri_list = [(int(I[t]), int(J[t]), int(K[t])) for t in tight]
        coords = [mp.mpf(str(p_exact[i][c])) for i in range(n) for c in range(2)]
        A_var = mp.mpf(str(cur_min))
        for _ in range(5):
            # Build residual F_row = s * det - A_var and Jacobian wrt (free_idx, A_var)
            m_eq = len(tri_list)
            nf = len(free_idx)
            Jmat = mp.matrix(m_eq, nf + 1)
            Fvec = mp.matrix(m_eq, 1)
            pos_of = {idx: col for col, idx in enumerate(free_idx)}
            for r_idx, ((i, j, k), sgn) in enumerate(zip(tri_list, signs)):
                xi, yi = coords[2 * i], coords[2 * i + 1]
                xj, yj = coords[2 * j], coords[2 * j + 1]
                xk, yk = coords[2 * k], coords[2 * k + 1]
                dt = (xj - xi) * (yk - yi) - (yj - yi) * (xk - xi)
                Fvec[r_idx] = sgn * dt - A_var
                grads = [
                    (2 * i, sgn * (yj - yk)),
                    (2 * i + 1, sgn * (xk - xj)),
                    (2 * j, sgn * (yk - yi)),
                    (2 * j + 1, sgn * (xi - xk)),
                    (2 * k, sgn * (yi - yj)),
                    (2 * k + 1, sgn * (xj - xi)),
                ]
                for g_idx, g_val in grads:
                    col = pos_of.get(g_idx)
                    if col is not None:
                        Jmat[r_idx, col] = g_val
                Jmat[r_idx, nf] = -mp.mpf(1)
            try:
                JT = Jmat.T
                step = mp.lu_solve(JT * Jmat, -(JT * Fvec))
            except Exception:
                break
            max_step = max(abs(step[col]) for col in range(nf + 1))
            if max_step > mp.mpf("1e-6"):
                break
            for col, idx in enumerate(free_idx):
                coords[idx] += step[col]
            A_var += step[nf]
            if max_step < mp.mpf("1e-35"):
                break
        # Convert to 40-digit exact Fractions and verify strictly improves or ties
        cand_exact: list[list[Q]] = []
        ok = True
        for i in range(n):
            row_q = []
            for c_i in range(2):
                idx = 2 * i + c_i
                if idx in pin_idx:
                    row_q.append(p_exact[i][c_i])
                else:
                    v = coords[idx]
                    if v < 0 or v > 1:
                        ok = False
                        break
                    row_q.append(Q(mp.nstr(v, 40)))
            if not ok:
                break
            cand_exact.append(row_q)
        if ok:
            cand_val, _ = exact_min_area(cand_exact, expected_n=n)
            if cand_val > val_exact:
                return cand_exact, cand_val

    return p_exact, val_exact


def verify_file(path: Path, do_polish: bool = False, out_path: Path | None = None) -> dict:
    raw = json.loads(path.read_text(), parse_float=Q)
    n = int(raw["n"])
    pts = raw["points"]
    val, tri = exact_min_area(pts, expected_n=n)

    if do_polish:
        pts_f = np.array([[float(x), float(y)] for x, y in pts], dtype=float)
        pol_pts, pol_val = polish_high_precision(pts_f)
        if pol_val > val:
            pts, val = pol_pts, pol_val
            val, tri = exact_min_area(pts, expected_n=n)
        if out_path is not None:
            # Write exact decimal strings (unquoted JSON numbers) for zero-float-loss reading
            lines = [
                "{\n",
                f'  "n": {n},\n',
                f'  "source": {json.dumps(raw.get("source", "neon-search"))},\n',
                f'  "seed": {json.dumps(raw.get("seed", 0))},\n',
                f'  "exact_area_fraction": "{val.numerator}/{val.denominator}",\n',
                f'  "exact_area_decimal_35": "{mp.nstr(mp.mpf(val.numerator) / mp.mpf(val.denominator), 35)}",\n',
                '  "points": [\n',
            ]
            for i, (qx, qy) in enumerate(pts):
                sx = str(qx) if qx.denominator == 1 else mp.nstr(mp.mpf(qx.numerator) / mp.mpf(qx.denominator), 40)
                sy = str(qy) if qy.denominator == 1 else mp.nstr(mp.mpf(qy.numerator) / mp.mpf(qy.denominator), 40)
                comma = "," if i + 1 < n else ""
                lines.append(f"    [{sx}, {sy}]{comma}\n")
            lines.append("  ]\n}\n")
            out_path.write_text("".join(lines))
            # Re-read and re-verify the written file verbatim!
            reread = json.loads(out_path.read_text(), parse_float=Q)
            val, tri = exact_min_area(reread["points"], expected_n=n)

    # Compare against benchmark & reference geometry
    if n == 16:
        target = TARGET_N16
        ref_raw = json.loads(N16_JSON.read_text())
        ref_np = np.array(ref_raw["points"], dtype=float)
        target_label = "7/341"
    elif n == 15:
        ref_pts, target = load_n15_reference()
        ref_np = np.array([[float(x), float(y)] for x, y in ref_pts], dtype=float)
        target_label = "Sudermann-Merx (points.txt)"
    else:
        raise ValueError(f"Unsupported n={n}")

    cand_np = np.array([[float(x), float(y)] for x, y in pts], dtype=float)
    d4_rms = min_d4_distance(cand_np, ref_np)
    delta = val - target
    beats = val > target

    # Count tight triangles within 1e-8 of minimum
    tris = np.array(list(combinations(range(n), 3)), dtype=int)
    I, J, K = tris[:, 0], tris[:, 1], tris[:, 2]
    areas_f = 0.5 * np.abs(
        (cand_np[J, 0] - cand_np[I, 0]) * (cand_np[K, 1] - cand_np[I, 1])
        - (cand_np[J, 1] - cand_np[I, 1]) * (cand_np[K, 0] - cand_np[I, 0])
    )
    tight_count = int(np.sum(areas_f <= float(val) + 1e-8))
    boundary_count = int(
        np.sum((cand_np[:, 0] <= 1e-9) | (cand_np[:, 0] >= 1.0 - 1e-9) | (cand_np[:, 1] <= 1e-9) | (cand_np[:, 1] >= 1.0 - 1e-9))
    )

    mp.mp.dps = 40
    val_dec = mp.nstr(mp.mpf(val.numerator) / mp.mpf(val.denominator), 30)
    tgt_dec = mp.nstr(mp.mpf(target.numerator) / mp.mpf(target.denominator), 30)
    delta_f = float(delta)

    res = {
        "file": str(out_path or path),
        "n": n,
        "exact_area_dec": val_dec,
        "target_label": target_label,
        "target_dec": tgt_dec,
        "delta_vs_target": delta_f,
        "beats_target": beats,
        "min_triple": list(tri),
        "tight_triangles_1e-8": tight_count,
        "boundary_points": boundary_count,
        "d4_rms_vs_record": d4_rms,
    }
    print(json.dumps(res, indent=2))
    return res


def main() -> None:
    if len(sys.argv) < 3:
        print("Usage:")
        print("  verify_and_refine.py test_lp <lp_test_case.json>")
        print("  verify_and_refine.py verify <candidate.json>")
        print("  verify_and_refine.py polish <in.json> <out.json>")
        raise SystemExit(1)

    cmd = sys.argv[1]
    if cmd == "test_lp":
        test_lp_case(Path(sys.argv[2]))
    elif cmd == "verify":
        verify_file(Path(sys.argv[2]), do_polish=False)
    elif cmd == "polish":
        out = Path(sys.argv[3]) if len(sys.argv) > 3 else None
        verify_file(Path(sys.argv[2]), do_polish=True, out_path=out)
    else:
        raise SystemExit(f"Unknown command: {cmd}")


if __name__ == "__main__":
    main()
