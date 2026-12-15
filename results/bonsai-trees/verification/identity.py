#!/usr/bin/env python3
"""Verify the polynomial identities in both infinite constructions over Z.

Sparse polynomials use sorted strings of variable names as monomials, e.g.
'xxy'. Lowercase letters encode P and uppercase letters D for an abstract
forest. The symbols x,y are the two formal variables in the proof.
"""

from fractions import Fraction
from math import comb, prod


class Poly(dict):
    def __add__(self, other):
        result = self.copy()
        for term, value in other.items():
            result[term] = result.get(term, 0) + value
        return Poly((t, v) for t, v in result.items() if v)

    def __sub__(self, other):
        return self + Poly((t, -v) for t, v in other.items())

    def __mul__(self, other):
        result = {}
        for u, m in self.items():
            for v, n in other.items():
                term = "".join(sorted(u+v))
                result[term] = result.get(term, 0) + m*n
        return Poly((t, v) for t, v in result.items() if v)

    def __pow__(self, exponent):
        return prod([self]*exponent, start=one)


one, x, y = Poly({"": 1}), Poly({"x": 1}), Poly({"y": 1})
p = one-y


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def symbol(a):
    return Poly({a: 1}), Poly({a.upper(): 1})


def union(*forests):
    return (prod((P for P, D in forests), start=one),
            sum((D for P, D in forests), start=Poly()))


def graft(*forests):
    P, D = union(*forests)
    return y+x*P, x*P+p*D


def factor(first, second, third, left, right):
    a, b, c, h, j = (f[0] for f in (first, second, third, left, right))
    return x**4 * y**4 * (h-j) * (b-a) * (c-a) * (c-b)


def universal_test():
    """Compute P and D directly with five arbitrary P,D input pairs."""
    a, b, c, h, j = map(symbol, "abchj")
    expected = factor(a, b, c, h, j)
    # List the six branches explicitly to check the permutation construction.
    even = union(graft(a, graft(h, b), graft(j, c)),
                 graft(b, graft(h, c), graft(j, a)),
                 graft(c, graft(h, a), graft(j, b)))
    odd = union(graft(a, graft(h, c), graft(j, b)),
                graft(b, graft(h, a), graft(j, c)),
                graft(c, graft(h, b), graft(j, a)))
    check(even[1] == odd[1], "proper descendants")
    t, u = graft(even), graft(odd)
    check(t[0]-u[0] == t[1]-u[1] == expected, "universal difference")
    first, second = graft(even, u), graft(odd, t)
    check(first[0]-second[0] == y*expected, "joined P")
    check(first[1]-second[1] == (y-p)*expected, "joined D")
    print("PASS universal polynomial identities for five arbitrary forest inputs")


def integrate(D):
    """Apply (1) monomial by monomial using exact beta integrals."""
    values = {}
    for term, coefficient in D.items():
        a, b = term.count("x"), term.count("y")
        check(a > 0 and a+b == len(term), "a parameter survived substitution")
        values[a] = values.get(a, Fraction()) + Fraction(coefficient, a*comb(a+b, b))
    return {i: q for i, q in values.items() if q}


def family_test():
    K, J = symbol("k"), symbol("j")
    L = graft()
    Q = graft(L)
    H = union(L, graft(Q, K))
    S = union(L, H)
    T = union(Q, graft(L, L, K))
    inputs = graft(S), union(L, graft(H)), graft(T)
    first = factor(*inputs, L, union())
    second = factor(*inputs, graft(L, graft(J)), graft(graft(L, J)))
    check(first == x**5 * y**8 * (x+y-one)**4 * (one+x*y), "identity (4)")
    check(second == x*y*first, "corollary")
    for gap in (first, second):
        check(bool(y*gap), "identical root polynomials")
        check(bool(integrate(gap)), "unexpected equality before joining")
        check(integrate((y-p)*gap) == {}, "nonzero coordinate after joining")
    print("PASS both symbolic substitutions, unequal P and zero integrated difference")


if __name__ == "__main__":
    universal_test()
    family_test()
