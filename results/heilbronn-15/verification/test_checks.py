import hashlib
import unittest
from bound import prove
from verify import Q, ROOT, SEED, json, read, score


class Checks(unittest.TestCase):
    def test_scale_and_degeneracy(self):
        points = [(0,0),(1,0),(0,1)]
        self.assertEqual(min(score(points,3))[0], Q(1,2))
        points[-1] = (Q(1,3),0)
        self.assertEqual(min(score(points,3))[0], 0)

    def test_invalid_inputs(self):
        p = read(SEED)
        for bad in [p[:-1], p[1:]+[p[1]], p[1:]+[[-1,0]], p[1:]+[[0,2]],
                    p[1:]+[[True,0]], p[1:]+[[.5,0]]]:
            with self.assertRaises(ValueError):
                list(score(bad))

    def test_reproduction(self):
        original = ROOT/'inputs/points.txt'
        for file, digest in [(original,'28f99d6d63723b597228e78e28a4ce723c16969a0b448657e42c0bac5a93490b'),
                             (SEED,'db55dbd9c8b9282791590c5e0c29fb35479438faede4cbb6ad8bca3bfbb1a48a')]:
            self.assertEqual(hashlib.sha256(file.read_bytes()).hexdigest(),digest)
        pts = [[Q(z) for z in row.split()] for row in original.read_text().splitlines()
               if row.strip() and not row.startswith('#')]
        refined = read(ROOT/'refined.json')
        areas = list(score(refined))
        self.assertEqual(len(areas),455)
        a = min(areas)[0]
        self.assertEqual(a,min(score([(1-y,x) for x,y in reversed(refined)]))[0])
        delta = a-min(score(pts))[0]
        self.assertTrue(0 < delta < Q(4,10**201))
        self.assertTrue(min(score(read(ROOT/'search-best.json')))[0] < a)

    def test_dual(self):
        x = read(ROOT/'refined.json')
        cert = json.loads((ROOT/'dual.json').read_text())
        prove(x,cert)
        cert['weights'][0] = [0]*31
        with self.assertRaises(ValueError):
            prove(x,cert)


if __name__ == '__main__':
    unittest.main()
