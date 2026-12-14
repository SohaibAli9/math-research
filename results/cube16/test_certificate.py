"""Small adversarial tests of the proof checker and equality placement."""

import unittest
from fractions import Fraction as Q

from verify import BITS, CENTERS, image, local, replay


class Controls(unittest.TestCase):
    def test_bad_trees(self):
        for text in ["X", "012", "L0", "+", "000", "01z"]:
            with (
                self.subTest(text=text),
                self.assertRaises((AssertionError, StopIteration, ValueError)),
            ):
                replay(iter(text.split()))

    def test_reference(self):
        vertices = local(CENTERS[0])
        coords = [
            (2, 0),
            (29, 33),
            (23, 0),
            (8, 33),
            (0, 10),
            (31, 23),
            (31, 2),
            (0, 31),
            (8, 12),
            (23, 21),
            (10, 2),
            (21, 31),
            (21, 10),
            (10, 23),
            (29, 12),
            (2, 21),
        ]
        self.assertEqual(vertices, {(Q(x, 31), 1 - Q(y, 33)) for x, y in coords})

    def test_generator_labels(self):
        for neg in [True, False]:
            for i, axis in enumerate([(1, 0), (0, 1)]):
                bit = BITS[8 >> i]
                a = image(bit, CENTERS[0], neg)
                b = image(BITS[0], CENTERS[0], neg)
                self.assertEqual(tuple(int(u != v) for u, v in zip(a, b)), axis)


if __name__ == "__main__":
    unittest.main()
