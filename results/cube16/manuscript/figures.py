"""Generate both vector figures from the same labelled points as the proof."""

import sys
from pathlib import Path
from itertools import combinations
from math import sqrt

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import BITS, CENTERS, image, area
from corner_check import q


def plot(name, points, indices):
    def xy(i):
        x, y = points[i]
        return 16 + 300 * float(x), 316 - 300 * float(y)

    def coords(ids):
        return " ".join("%.7f,%.7f" % xy(i) for i in ids)

    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="332" height="332" viewBox="0 0 332 332">',
        '<rect x="16" y="16" width="300" height="300" fill="#ffffff" stroke="#193644" stroke-width="1.5"/>',
    ]
    # Outline the exposed vertices in cyclic order.
    hull = []
    for order in [
        sorted(range(16), key=points.__getitem__),
        sorted(range(16), key=points.__getitem__, reverse=True),
    ]:
        chain = []
        for i in order:
            while (
                len(chain) >= 2
                and area(points[chain[-2]], points[chain[-1]], points[i]) <= 0
            ):
                chain.pop()
            chain.append(i)
        hull.extend(chain[:-1])
    assert len(hull) == 8
    out.append(
        f'<polygon points="{coords(hull)}" fill="#eaf4f2" stroke="#48877e" stroke-width="1.6"/>'
    )
    out.append(
        f'<polygon points="{coords(indices)}" fill="#f3bc75" stroke="#a65210" stroke-width="2.1"/>'
    )
    for i in range(16):
        x, y = xy(i)
        out.append(
            f'<circle cx="{x}" cy="{y}" r="5.1" fill="#102f42" stroke="white" stroke-width="1.1"/>'
        )
    (HERE / name).write_text("\n".join(out + ["</svg>"]) + "\n")


if __name__ == "__main__":
    p = [image(b, CENTERS[0], True) for b in BITS]
    t = min(combinations(range(16), 3), key=lambda ids: abs(area(*(p[i] for i in ids))))
    plot("beyleveld.svg", p, t)
    pts = q.points()
    for i, j, k in combinations(range(16), 3):
        (x, y), (a, b), (c, d) = [pts[h] for h in (i, j, k)]
        det = q.sub(q.mul(q.sub(a, x), q.sub(d, y)), q.mul(q.sub(b, y), q.sub(c, x)))
        if q.absolute(det) == q.times(2 * q.D, q.AREA):
            break
    else:
        raise ValueError("no contact")
    plot(
        "corner.svg",
        [tuple((a + b * sqrt(53)) / q.D for a, b in pt) for pt in pts],
        (i, j, k),
    )
