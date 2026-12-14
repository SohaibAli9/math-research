"""Small adversarial tests for closed half-planes and local certificates."""

import json
import unittest
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

import local
from overlap import BOX, P, clip, close, fits


class Controls(unittest.TestCase):
    def test_closed(self):
        edge = clip(BOX, (-1, 0, 0))
        self.assertEqual(set(edge), {(0, 0, 1), (0, 33, 1)})
        self.assertEqual(clip(edge, (0, 1, -33)), ((0, 33, 1),))
        self.assertEqual(clip(edge, (-1, 0, -1)), ())
        segment = clip(edge, (0, 2, -1))
        self.assertEqual(set(segment), {(0, 1, 2), (0, 33, 1)})
        self.assertEqual(clip(segment, (0, -2, 1)), ((0, 1, 2),))

    def test_areas(self):
        self.assertFalse(fits((0, 0, 1), (1, 0, 1), (0, 41, 1)))
        self.assertTrue(fits((0, 0, 1), (1, 0, 1), (0, 42, 1)))
        self.assertTrue(all(fits(a, b, c) for a, b, c in combinations(P, 3)))
        self.assertTrue(all(close((p,), i) for i, p in enumerate(P)))
        self.assertTrue(
            all(
                not close((p,), j) for i, p in enumerate(P) for j in range(16) if i != j
            )
        )

    def test_bad_dual(self):
        data = json.loads((local.HERE / "weights16.json").read_text())
        data[0] = {}
        p = local.grid(16)
        with (
            patch.object(local, "grid", return_value=p),
            patch.object(Path, "read_text", return_value=json.dumps(data)),
            self.assertRaises(AssertionError),
        ):
            local.solve(16)


if __name__ == "__main__":
    unittest.main()
