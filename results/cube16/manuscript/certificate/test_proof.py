"""Controls for both charts, independent of the tree generator."""

import unittest
from itertools import combinations

from verify import (
    BITS,
    ONE,
    TARGET,
    ZERO,
    K,
    Q,
    image,
    local,
    near,
    outside,
    replay,
)


class Controls(unittest.TestCase):
    def test_bad_leaves(self):
        for neg in (0, 1):
            for token in ("+", "X", "L", "012", "000", "01z"):
                with (
                    self.subTest(neg=neg, token=token),
                    self.assertRaises((AssertionError, ValueError, StopIteration)),
                ):
                    replay(iter([token]), neg)

    def test_symmetry_planes(self):
        self.assertFalse(outside((3, 2, 2, 1)))
        self.assertTrue(outside((4, 2, 4, 4)))
        self.assertTrue(outside((2, 3, 1, 1)))

    def test_symmetries(self):
        u, v, s, t = 2, 3, 5, 7
        for neg in (0, 1):
            for a, b, c, d in BITS:
                x, y = image((a, b, c, d), (u, v, s, t), neg, 19)
                self.assertEqual(
                    image((b, a, c, d ^ neg), (s, t, u, v), neg, 19), (y, x)
                )
                self.assertEqual(
                    image((a, b ^ neg, d, c), (v, u, t, s), neg, 19),
                    (x, 19 - y if neg else y),
                )

    def test_radii(self):
        for i in (0, 1):
            self.assertFalse(near((0, 0, 0, 0), 1, i))
            cells = [(67, 277, 323, 62), (66, 264, 310, 62)]
            self.assertTrue(near(cells[i], 1024, i))

    def test_figures_and_minors(self):
        p = local(0)
        q = local(1)
        self.assertEqual(
            set(q),
            {
                (K(Q(x, 31)), K(Q(y, 33)))
                for x, y in [
                    (0, 2),
                    (0, 23),
                    (2, 12),
                    (2, 33),
                    (8, 0),
                    (8, 21),
                    (10, 10),
                    (10, 31),
                    (21, 2),
                    (21, 23),
                    (23, 12),
                    (23, 33),
                    (29, 0),
                    (29, 21),
                    (31, 10),
                    (31, 31),
                ]
            },
        )
        cols = [p[i] for i in (8, 4, 2, 1)]
        self.assertEqual(
            cols,
            [
                (K(Q(51, 22), Q(-5, 22)), ZERO),
                (ZERO, K(Q(16, 14), Q(-1, 14))),
                (K(Q(8, 11), Q(-1, 11)), K(Q(-13, 28), Q(3, 28))),
                (K(Q(-45, 22), Q(7, 22)), K(Q(9, 28), Q(-1, 28))),
            ],
        )
        c = K(Q(1, 2), Q(1, 2))
        ratios = [c + K(Q(6)), c + ONE, ONE, -ONE, -c, K(Q(-2))]
        for ((x, y), (a, b)), ratio in zip(combinations(cols, 2), ratios, strict=True):
            self.assertEqual(x * b - y * a, TARGET[0] * ratio)
        self.assertEqual(c * c - c, K(Q(13)))


if __name__ == "__main__":
    unittest.main()
