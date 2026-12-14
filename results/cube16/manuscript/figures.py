"""Generate both vector figures from the same labelled points as the proof."""

import sys
from itertools import combinations
from math import sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "certificate"))
from verify import BITS, CENTERS, ONE, TARGET, area, image


def plot(name, points, indices):
    def xy(i):
        x, y = points[i]
        return 16 + 300 * float(x), 316 - 300 * float(y)

    def coords(ids):
        return " ".join("{:.7f},{:.7f}".format(*xy(i)) for i in ids)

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
    for neg, name in enumerate(("corner.svg", "beyleveld.svg")):
        p = [image(bit, CENTERS[neg], neg, ONE) for bit in BITS]
        tri = next(
            t
            for t in combinations(range(16), 3)
            if area(*(p[i] for i in t)) in (TARGET[neg], -TARGET[neg])
        )
        plot(
            name,
            [tuple(float(a) + float(b) * sqrt(53) for a, b in pt) for pt in p],
            tri,
        )
