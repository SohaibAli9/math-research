#!/usr/bin/env python3
"""Exact verification and witness generator for CHAIN.md."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, isqrt

from check_matrices import rank
from construct import residues, round_down
from verify import exact, require


# Rows of the three 8 by 9 coefficient matrices for y=(u,v,w).
PENCIL = (
    "001002110 002102000 001100010 001210110 "
    "002022000 001002010 000211020 000020210",
    "200212212 201121212 100000202 001202020 "
    "002210000 201010112 202121110 200212101",
    "000221102 022110220 000000211 002222220 "
    "011202002 022022102 001102110 020202212",
)
COEFF = tuple([[int(c) for c in row] for row in s.split()] for s in PENCIL)
RAYS = tuple(z for z in product(range(3), repeat=3) if any(z)
             and next(x for x in z if x) == 1)
POINTS = tuple(v for v in RAYS if v[1] and v[2])
CROSS = (1, 0, 0)


def missing(y):
    require(y != CROSS)
    if not y[1]:
        return 0
    if not y[2]:
        return 1
    return POINTS.index(y) + 2


def pencil(y):
    return [[sum(s*mat[i][j] for s, mat in zip(y, COEFF)) % 3
             for j in range(9)] for i in range(8)]


def offset(y):
    u, v, w = y
    return [(u+w)%3, (u+v)%3, 0, 0, u, u, 0, 0, 0]


def check_pencil():
    require(len(RAYS) == 13 and len(POINTS) == 6)
    for y in RAYS:
        p = pencil(y)
        absent = {0, 1, 8} if y == CROSS else {missing(y)}
        require(all(all(row[k] == 0 for k in absent) for row in p))
        # Pad the retained columns with zero columns for the square rank routine.
        rows = [[a for k,a in enumerate(r) if k not in absent] for r in p]
        require(rank([r+[0]*(8-len(r)) for r in rows]) == 9-len(absent))


def digit_list(L, k, maximum):
    """L base-nine digits, with optional redundancy."""
    require(0 <= k <= maximum*(9**L-1)//8)
    digits = []
    for r in reversed(range(L)):
        d = min(maximum, k//9**r)
        digits.append(d)
        k -= d*9**r
    require(k == 0)
    return list(reversed(digits))


def bits(d):
    require(0 <= d <= 11)
    return [d & 1, (d >> 1) & 1, int(d >= 4), int(d >= 8)]


def coefficients(L, first, second):
    result = []
    digits = zip(digit_list(L, first, 11), digit_list(L, second, 8))
    for j,(a,b) in enumerate(digits,1):
        row = []
        for e,bit in enumerate(bits(a)+bits(b+a%4)):
            positive = (L-j+(e%4 == 1)) % 2 == 0
            row.append(0 if positive == bit else 2)
        result.append(row + [1])
    result.append([0, 1, 1, 1, 0, 1, 1, 1, 1])
    return result


def matrix(x, y, coef):
    """Literal homogeneous matrix, including all entries of the final row."""
    n = len(x)
    require(n == len(coef))
    prev = (0,) + tuple(x[:-1])
    rows = [[0]*i+[z]+[0]*(n-i-1)+[prev[i]]*9 for i, z in enumerate(x)]
    rows.extend([0]*n + row for row in pencil(y))
    rows.append(list(prev) + [(c+sum(a*r[e] for a, r in zip(x, coef))) % 3
                              for e, c in enumerate(offset(y))])
    return rows


def brute(L, first, second):
    coef = coefficients(L, first, second)
    A = B = 0
    for y in product(range(3), repeat=3):
        for x in product(range(3), repeat=L+1):
            weight = 9**(L+10-rank(matrix(x, y, coef)))
            A += weight
            if y[0] == 0:
                B += weight
    return A, B


def alpha(b):
    return 2 if b % 3 == 0 else -1


def counts(L, first=0, second=0):
    c = coefficients(L, first, second)
    n = L+1
    H = sum(9**(j-1)*2**(n-j+1) for j in range(1, n+1))
    R = 11**n - 9**n - H
    A = B = 9**(n+9) + 9**8*H + 9**7*R
    for y in RAYS:
        if y == CROSS:
            A += 2*(9**(n+2) + 9**2*H + 9*R)
            continue
        e = missing(y)
        h = offset(y)[e]
        # At x=0 the offset may itself increase the rank.
        value = 9**n * (1+8*int(h == 0)) + exact(R, 9)
        tail = alpha(h)
        for j in reversed(range(n)):
            total = 2**(n-j)
            zeros = exact(total + tail*alpha(c[j][e]), 3)
            require(0 <= zeros <= total)
            value += 9**j * (total + 8*zeros)
            tail *= alpha(c[j][e]-1)
        A += 2*value
        if not y[0]:
            B += 2*value
    return A, B


@cache
def region(L, defect):
    N = 9**L
    A, B = counts(L)
    order = 9**(L+10)*3**(L+6)
    require(9**(L+10) <= A < order and A % 2 == 1 and 0 < B <= A)
    if defect:
        T, offset0 = order-A, -8*B
        lo, hi, c = F(N, 160 if L == 56 else 256), F(49*N, 50), F(11, 25)
    else:
        T, offset0 = A, 8*B
        lo, hi, c = F(N, 50 if L == 16 else 128), F(49*N, 50), F(25, 4)
    require(T >= 9**10*N and 9**14 <= lo < hi <= F(49*N, 50))
    for x in (lo, hi):
        bound = F(117*N, 50) - F(413, 200)*x
        require(bound > 0 and (c*T)**4 <= bound**4*x**3)
    return lo*T+offset0, hi*T+offset0, T, offset0, order


def lengths(defect):
    return range(56, 76) if defect else range(16, 66)


def intervals(defect):
    target = 9**(151 if defect else 41)
    end = 9**(199 if defect else 144)
    for L in lengths(defect):
        start, stop, *_ = region(L, defect)
        require(start <= target < stop, (L, target, start, stop))
        target = stop
    require(target >= end)


def initial_norm(C, T, residue, defect):
    X = C + (17 if defect else -17)*C*C/T
    if not defect:
        us, vs = residues(residue)
        u = round_down(isqrt(int(X))-1, us, 24)
        v = round_down(isqrt(int((X-u*u)/3)), vs, 8)
        s = u*u + 3*v*v
        require(s % 16 == residue and 0 <= X-s and (X-s)**4 <= 100**4*X)
    else:
        # Use half-integer coordinates for a smaller one-sided gap.
        u0 = isqrt(int(4*X))
        u0 -= (u0-1) % 2
        if u0 % 3 == 0:
            u0 -= 2
        rest = (4*X-u0*u0)/3
        v0 = isqrt(int(rest))
        if v0*v0 < rest:
            v0 += 1
        if v0 % 2 == 0:
            v0 += 1
        if (u0-v0) % 4:
            v0 = -v0
        u = abs(exact(u0+3*v0, 4))
        v = abs(exact(u0-v0, 4))
        s = u*u + 3*v*v
        require(0 <= s-X and (s-X)**4 <= 7**4*X)
    require(gcd(s, 6) == 1 and s > 1 and abs(C-s) <= C/1000)
    return u, v


def witness(target, defect=False, L=None):
    if L is None:
        L = next(l for l in lengths(defect)
                 if region(l, defect)[0] <= target <= region(l, defect)[1])
    low, high, T, b, order = region(L, defect)
    require(low <= target <= high)
    require(target % 16 == 0 if defect else target % 2 == 1)
    C = F(target-b, T)
    residue = None if defect else (target-b)*pow(T, -1, 16) % 16
    u, v = initial_norm(C, T, residue, defect)
    s = u*u+3*v*v
    D = exact((target-(s*T+b)) * (-1 if defect else 1), 16)
    max_i, max_j = exact(11*(9**L-1), 8), 9**L-1
    require(s*(s+8) <= D <= s*(max_i+max_j-s))
    i = D*pow(8, -1, s) % s
    j = exact(D-i*(s+8), s)
    if j > max_j:
        turns = (j-max_j+s+7)//(s+8)
        i += turns*s
        j -= turns*(s+8)
    require(0 <= i <= max_i and 0 <= j <= max_j)
    A, B = counts(L, i, j)
    A0, B0 = counts(L)
    require((A, B) == (A0+16*(i+j), B0+16*i))
    k = s*A+8*B
    n = s*order
    require(n % 2 == 1 and 0 < k < n and n % 16 == k % 16)
    require((n-k if defect else k) == target)
    return L, u, v, i, j


def run():
    check_pencil()
    print("PASS all 13 projective points of the 8 by 9 pencil")
    assignments = 0
    for L in range(1, 5):
        M = 11*(9**L-1)//8
        A, B = counts(L)
        for i, j in ((0, 0), (1, 2), (3, 7), (M, 9**L-1)):
            expected = A+16*(i+j), B+16*i
            require(brute(L, i, j) == expected == counts(L, i, j))
            assignments += 3**(L+4)
    print("PASS", assignments, "literal matrix evaluations, including redundant digits")
    n = 0
    for defect in (False, True):
        intervals(defect)
        for L in lengths(defect):
            low, high, *_ = region(L, defect)
            for residue in ((0,) if defect else range(1, 16, 2)):
                for value in (int(low)+17, int((low+high)/2), int(high)):
                    witness(value-(value-residue) % 16, defect, L)
                    n += 1
    print("PASS 50 intervals for class counts and 20 for deficiencies")
    print("PASS", n, "witnesses near endpoints and midpoints")
    for value, flag in ((9**41, False), (9**151+7, True)):
        print("PASS", "deficiency" if flag else "class count", value, witness(value, flag))


if __name__ == "__main__":
    run()
