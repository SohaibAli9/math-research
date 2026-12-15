#!/usr/bin/env python3
"""Small, exact tests of the large-t construction in CLASS_COUNTS.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

from verify import require


def zeros(n):
    return [[0]*n for _ in range(n)]


def rank(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    out = 0
    for j in range(n):
        pivot = next((i for i in range(out, n) if a[i][j] % 3), None)
        if pivot is None:
            continue
        a[out], a[pivot] = a[pivot], a[out]
        for i in range(out+1, n):
            c = a[i][j]*a[out][j] % 3
            if c:
                a[i] = [(x-c*y) % 3 for x, y in zip(a[i], a[out])]
        out += 1
    return out


def weight(mat):
    return 9**(len(mat)-rank(mat))


def check_groups():
    # Coordinates are (r, x, y, z) with r in C7 (or zero) and z=(u*,v*).
    # P uses M(u,v) = [[u,v],[v,0]]. The extension adds a scalar block u.
    def count(extend):
        length = 3 if extend else 2
        zero = (0, (0,)*length, (0,)*length, (0, 0))

        def mul(g, h):
            r, x, y, z = g
            a, b, c, d = h
            u = x[0]*c[0] + (x[2]*c[2] if extend else 0)
            v = x[0]*c[1]+x[1]*c[0]
            return ((r + (pow(2, x[-1], 7) if extend else 1)*a) % 7,
                    tuple((i+j) % 3 for i, j in zip(x, b)),
                    tuple((i+j) % 3 for i, j in zip(y, c)),
                    ((z[0]+d[0]+u) % 3, (z[1]+d[1]+v) % 3))

        gens = []
        if extend:
            gens.append(((1, *zero[1:]), 7))
        for block, width in [(1, length), (2, length), (3, 2)]:
            for i in range(width):
                g = list(zero)
                g[block] = tuple(int(i == j) for j in range(width))
                gens.append((tuple(g), 3))
        conjugators = []
        for g, order in gens:
            inv = zero
            for _ in range(order-1):
                inv = mul(inv, g)
            require(mul(inv, g) == mul(g, inv) == zero)
            conjugators.append((g, inv))
        vectors = list(product(range(3), repeat=length))
        unseen = set(product(range(7 if extend else 1), vectors, vectors,
                             product(range(3), repeat=2)))
        size = len(unseen)
        classes = 0
        while unseen:
            classes += 1
            todo = [unseen.pop()]
            while todo:
                g = todo.pop()
                for a, b in conjugators:
                    h = mul(mul(a, g), b)
                    if h in unseen:
                        unseen.remove(h)
                        todo.append(h)
        return size, classes

    k0 = sum(weight([[0, v], [v, 0]]) for v in range(3))
    k1 = sum(weight([[u, v], [v, 0]]) for u in (1, 2) for v in range(3))
    plain, mixed = count(False), count(True)
    require(plain == (729, k0+k1) and mixed == (45927, 15*k0+7*k1))
    print('PASS direct conjugation orbits, (order, classes)', plain, mixed)


def high_block(a, delta, u, v):
    s = len(a)
    mat = zeros(4*s)
    for i in range(s):
        for j in range(s-i):
            if i or not delta[i+j]:
                mat[i][j] = a[i+j]
        mat[i][i+s] = mat[i+s][i] = u+v
        mat[2*s+i][2*s+i] = a[i]
        mat[2*s+i][3*s+i] = mat[3*s+i][2*s+i] = v
        mat[3*s+i][3*s+i] = u
    return mat


rho = Q(11, 81)


def prefix(bits):
    return 1+sum(Q(2+16*bit, 81)*rho**i for i, bit in enumerate(bits))


def check_high():
    checked = 0
    for s in range(1, 5):
        for bits in product(range(2), repeat=s):
            for u, v in product(range(3), repeat=2):
                k = sum(weight(high_block(a, bits, u, v))
                        for a in product(range(3), repeat=s))
                if (u, v) == (0, 0):
                    require(k == 9**(4*s)*prefix(bits))
                else:
                    require(k <= 9**(4*s)/Q(3**s))
                    if (u, v) == (1, 0):
                        require(k == 11**s)
                    if (u, v) == (0, 1):
                        require(k == 3**s)
                checked += 1
    print('PASS', checked, 'high block sums, all switches for sizes 1 through 4')


def selector(coords, y, subset):
    # A two-tree arithmetic branching program. The matrix is I minus
    # adjacency, homogenized by y, with the sink row and source column deleted.
    k = len(coords)//2
    edges = []
    order = [0]

    def tree(inputs, reverse):
        nodes = {(): 0}
        for z in inputs:
            extended = {}
            for label, root in nodes.items():
                for bit in (0, 1):
                    a, b = (y-z, y+z) if bit == 0 else (z, 2*y-z)
                    i = len(order)
                    order.extend([i, i+1])
                    if reverse:
                        edges.extend([(i, root, a), (i+1, i, b)])
                    else:
                        edges.extend([(root, i, a), (i, i+1, b)])
                    extended[label+(bit,)] = i+1
            nodes = extended
        return nodes

    left = tree(coords[:k], False)
    offset = len(order)
    saved, order = order, [0]
    saved_edges, edges = edges, []
    right = tree(coords[k:], True)
    size = offset+len(order)
    edges = saved_edges + [(i+offset, j+offset, w) for i, j, w in edges]
    edges.append((0, offset, y))
    for row in subset:
        edges.append((left[row[:k]], right[row[k:]]+offset, -y))
    mat = zeros(size)
    for i in range(size):
        mat[i][i] = y
    for i, j, a in edges:
        mat[i][j] -= a
    return [row[1:] for i, row in enumerate(mat) if i != offset]


def check_selector():
    tests = 0
    for l in range(2, 6):
        bits = list(product(range(2), repeat=l))
        for subset in (set(), set(bits), set(bits[::3]), {bits[-1]}):
            for coords in product(range(3), repeat=l):
                require(selector(coords, 0, subset) == selector(coords, 0, set()))
                for y in (1, 2):
                    mat = selector(coords, y, subset)
                    require(len(mat) == 4*(2**(l//2)+2**(l-l//2))-7)
                    wanted = int(tuple(x*y % 3 for x in coords) in subset)
                    require(len(mat)-rank(mat) == wanted, (coords, y, subset))
                    tests += 1
    print('PASS', tests, 'homogeneous selector nullities and zero-slice independence')


def check_intervals():
    lo, hi = Q(36, 35), Q(44, 35)
    require(16*Q(11, 70)*lo/hi > 1)
    require(lo**16 < Q(8, 5) and 18 < hi**16 < 40)
    require(16*hi**15*Q(9, 35) <= 200)
    require(200*(9*rho**2)**10 < Q(1, 10))
    require(24*Q(9, 3**31)**10 < Q(1, 10))
    require(1+Q(1, 3**7)+2*Q(1, 3**10) < Q(11, 10))
    require((2-Q(1, 9**10))*Q(10, 11) > Q(8, 5))
    # Verify a finite grid of the greedy interval choices with exact fractions.
    from math import prod
    for number in range(16, 181):
        value = Q(number, 10)
        values = [Q(1)]*16
        for i in range(8):
            low = [v+Q(2,81)*rho**i for v in values]
            for j in range(17):
                values = [x+(Q(16,81)*rho**i if h < j else 0) for h, x in enumerate(low)]
                if prod(x+Q(1,35)*rho**(i+1) for x in values) <= value <= prod(
                        x+Q(9,35)*rho**(i+1) for x in values):
                    break
            else:
                raise AssertionError(value)
        require(0 <= value-prod(values) <= 200*rho**8)
    for l0, l1 in ((1, 1), (15, 7)):
        for r in (1, 2, 10, 31):
            a, b, c = l0*9**(4*r), l1*11**r, l0*3**r
            require(gcd(b, c) == 1 and a > b*c)
            for total in (a, a+1, 2*a-1, 9**(4*r+6)*a+19):
                i = total//a-1
                rem = total-i*a
                j = rem*pow(b, -1, c) % c
                k = (rem-b*j)//c
                require(min(i,j,k) >= 0 and a*i+b*j+c*k == total and max(j,k) < 2*a)
    print('PASS interval overlap, finite prefix bounds and coin arithmetic')


if __name__ == '__main__':
    check_groups()
    check_high()
    check_selector()
    check_intervals()
