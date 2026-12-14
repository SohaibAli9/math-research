"""Cross one or more orientation boundaries from the exact 16-point benchmark."""

import numpy as np

from search import det, polish
from verify import HERE, SCALE, TRIPLES, json, score


def main():
    src = json.loads((HERE.parent / "inputs/config_n16.json").read_text())["points"]
    base = np.rint(np.array(src) * [31, 33]) / [31, 33]
    used = {np.packbits(det(base) > 0).tobytes()}
    rows = []
    for parent in range(9):
        if parent == 0:
            p = base
        else:
            p = (
                np.array(
                    max(
                        (r for r in rows if not r["expanded"]), key=lambda r: r["value"]
                    )["points"]
                )
                / SCALE
            )
            for r in rows:
                if np.array_equal(p, np.array(r["points"]) / SCALE):
                    r["expanded"] = True
        for t in np.argsort(abs(det(p)))[:76]:
            ids = TRIPLES[t]
            for i, j, k in (ids, ids[1:] + ids[:1], ids[2:] + ids[:2]):
                u = p[k] - p[j]
                foot = p[j] + u * ((p[i] - p[j]) @ u) / (u @ u)
                for beta in (0.15, 0.9):
                    trial = p.copy()
                    trial[i] = np.clip(foot + beta * (foot - p[i]), 0, 1)
                    d = det(trial)
                    key = np.packbits(d > 0).tobytes()
                    if key in used or min(abs(d)) < 1e-8:
                        continue
                    used.add(key)
                    g = np.rint(polish(trial) * SCALE).astype(np.int64).tolist()
                    if np.packbits(det(np.array(g) / SCALE) > 0).tobytes() != key:
                        continue
                    rows.append(
                        {
                            "step": parent,
                            "point": i,
                            "line": [j, k],
                            "factor": beta,
                            "points": g,
                            "value": score(g),
                            "expanded": False,
                        }
                    )
        print(parent, len(rows), max(r["value"] for r in rows) / 2e30, flush=True)
    (HERE / "crossings.jsonl").write_text(
        "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)
    )


if __name__ == "__main__":
    main()
