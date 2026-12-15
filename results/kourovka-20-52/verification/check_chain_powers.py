#!/usr/bin/env python3
"""Signed rows in the matrix of CHAIN.md, with exact deficiency witnesses."""
from itertools import combinations, product
from math import gcd
from pathlib import Path

from chain import counts, coefficients, matrix
from check_matrices import rank
from verify import exact, require


def direction(color):
    require(color in range(4))
    return (1, 1, 1 if color % 2 == 0 else 2, 1 if color < 2 else 2, 1, 1, 1, 1, 1)


def marked_matrix(x, y, coef, colors):
    n = len(x)
    require(len(colors) == n-1)
    mat = matrix(x,y,coef)
    for i,c in enumerate(colors,1):
        for e,v in enumerate(direction(c)):
            mat[i][n+e] = v*x[i-1] % 3
            mat[-1][n+e] = (mat[-1][n+e]+(v-1)*coef[i][e]*x[i]) % 3
    return mat


def monotone(k):
    return exact(9**(k+1)-2**(k+1),7)


def segment_product(colors, allowed):
    start = 0
    value = 1
    for i,c in enumerate(colors,1):
        if c in allowed:
            value *= monotone(i-start)
            start = i
    return value * monotone(len(colors)+1-start)


def multiplicities(colors):
    n = len(colors)+1
    a = monotone(n)
    b = sum(segment_product(colors,{c}) for c in range(4))-4*a
    d = sum(segment_product(colors,set(t)) for t in combinations(range(4),2))-6*a-3*b
    e = 11**n-a-b-d
    require(all(v >= 0 for v in (a,b,d,e)))
    return a,b,d,e


def shift(colors):
    _,_,d,e = multiplicities(colors)
    return (9**6-9**7)*d+(9**5-9**7)*e


def literal(colors, i, j):
    L = len(colors)
    c = coefficients(L,i,j)
    A = B = 0
    for y in product(range(3),repeat=3):
        for x in product(range(3), repeat=L+1):
            value = 9**(L+10-rank(marked_matrix(x,y,c,colors)))
            A += value
            if y[0] == 0:
                B += value
    a,b = counts(L,i,j)
    require((A,B) == (a+shift(colors), b+shift(colors)))
    return 3**(L+4)


def direct_weights(colors):
    # Independent aggregation over binary supports. This does not use any
    # formula for how products of monotone segments count possible descents.
    ans = [0]*4
    for word in product((0,1), repeat=len(colors)+1):
        ds = {c for c,u,v in zip(colors,word,word[1:]) if u and not v}
        ans[min(3,len(ds))] += 9**word.count(0)*2**sum(word)
    require(tuple(ans) == multiplicities(colors))


def transfer_check(colors):
    states = {(0,0):9,(1,0):2}
    for color in colors:
        dst = {}
        for (u,m),t in states.items():
            for v,w in ((0,9),(1,2)):
                key = v, (m | (1 << color) if u and not v else m)
                dst[key] = dst.get(key,0)+w*t
        states = dst
    result = [0]*4
    for (_,m),t in states.items():
        result[min(3,m.bit_count())] += t
    require(tuple(result)==multiplicities(colors))


def check_row(row):
    exponent,L,word,u,v,i,j = row.split()
    exponent,L,u,v,i,j = map(int,(exponent,L,u,v,i,j))
    require(len(word)==L and set(word) <= set("0123"))
    colors = tuple(map(int,word))
    transfer_check(colors)
    s = u*u+3*v*v
    require(s>1 and gcd(s,6)==1)
    A,B = counts(L,i,j)
    w = shift(colors)
    require((A+w) >= (B+w) >= 9**(L+10))
    n = s*9**(L+10)*3**(L+6)
    k = s*(A+w)+8*(B+w)
    require(n % 2 == 1 and n-k == 16 << exponent)
    return exponent


def run():
    # The four directions are projective points with no dependent triple.
    for sub in combinations(range(4),3):
        require(rank([[direction(c)[j] for j in (0,2,3)] for c in sub]) == 3)
    total = 0
    for colors in ((0,1), (0,1,2), (3,1,2,0), (1,2,0,1,3)):
        L = len(colors)
        total += literal(colors, (9**L-1)*11//8, (9**L-1)//2)
    for colors in ((0,)*7,(0,1,0,1,1,2,3,1),(3,2,1,0,2,3,1,2,1,2)):
        direct_weights(colors)
    print("PASS", total, "literal evaluations with signed rows and direct support counts")
    path = Path(__file__).with_name("chain_powers.txt")
    values = [check_row(line) for line in path.read_text().splitlines() if not line.startswith("#")]
    require(values==[184,220,230,234,244,270,274])
    print("PASS signed chain certificates", values)
    return set(values)


if __name__ == "__main__":
    run()
