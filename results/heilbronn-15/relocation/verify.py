"""Reproduce the two optimal packing counts. Standard library only."""

import sys
from hashlib import sha256
from fractions import Fraction as Q
from cells import P, ROOT, anchors, groups, clip, BOX
import pack
import stress

sys.path.insert(0, str(ROOT))
from verification.verify import score

WITNESSES = {
    8: (
        (0, 1, 2, 3, 4, 7, 11, 14),
        [(655369, 56833, 17250), (212476, 183727, 6435), (332588, 518933, 18088)],
    ),
    7: (
        (0, 1, 2, 3, 4, 11, 14),
        [
            (4299982, 200004, 100000),
            (1000080, 1200084, 100000),
            (1200144, 200030, 100000),
            (1400051, 2300005, 100000),
            (4099982, 1199963, 100000),
        ],
    ),
}


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert not clip(BOX, (1, 0, -45))
    assert len(clip(BOX, (1, 0, -10))) == 4
    assert len(P) == 15 and len(set(P)) == 15
    assert (
        sha256((ROOT / "evolution/rational.json").read_bytes()).hexdigest()
        == "dfb700c5276e6f6705aedc6ef9d6b81c4fd53cdd6d5ae68e1b6b8d73194f332a"
    )
    assert len(set(stress.FIXED + stress.FREE)) == 13
    assert all(0 <= x <= 45 and 0 <= y <= 33 and z == 1 for x, y, z in P)
    stress.check()
    for k, (ids, extra) in WITNESSES.items():
        pts = [[Q(x, 45 * z), Q(y, 33 * z)] for x, y, z in [P[i] for i in ids] + extra]
        v = min(score(pts, len(pts)))[0]
        assert v > Q(31, 1485) and len(ids) == len(set(ids)) == k
        print("retained", k, "total", len(pts), "witness minimum", v, flush=True)
        choices = list(anchors(k))
        assert len(choices) == {7: 26, 8: 2}[k]
        count = 0
        for fixed in choices:
            for polys in groups(fixed, len(extra) + 1):
                count += 1
                assert len(polys) == len(extra) + 1
                assert pack.pack(fixed, polys) is None
        print(
            "anchor sets",
            len(choices),
            "tuples",
            count,
            "nodes",
            pack.nodes,
            "stress exclusions",
            pack.exclusions,
            flush=True,
        )


if __name__ == "__main__":
    verify()
