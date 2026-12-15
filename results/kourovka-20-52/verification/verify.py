#!/usr/bin/env python3
"""Exact multiplication and class-number tests. Uses only Python's standard library."""
from functools import cache
from itertools import product
from math import gcd, prod
from typing import NamedTuple


def require(condition, data=None):
    if not condition:
        raise AssertionError(data)


def exact(a, b):
    q, r = divmod(a, b)
    require(r == 0, (a, b))
    return q


class Group(NamedTuple):
    elements: tuple  # identity first
    mul: object


def cyclic(n):
    return Group(tuple(range(n)), lambda x, y: (x + y) % n)


def semidirect(normal, complement, action):
    def mul(g, h):
        x, a = g
        y, b = h
        return normal.mul(x, action(a, y)), complement.mul(a, b)
    return Group(tuple(product(normal.elements, complement.elements)), mul)


def direct(g, h):
    return semidirect(g, h, lambda a, y: y)


def vectors(p, d):
    return Group(tuple(product(range(p), repeat=d)),
                 lambda x, y: tuple((a+b) % p for a, b in zip(x, y)))


def heisenberg(p):
    def mul(u, v):
        a, b, c = u
        x, y, z = v
        return (a+x) % p, (b+y) % p, (c+z+a*y) % p
    return Group(tuple(product(range(p), repeat=3)), mul)


def frobenius(n, h, u):
    require(n > 1 and h > 1 and pow(u, h, n) == 1)
    require(all(gcd(pow(u, a, n)-1, n) == 1 for a in range(1, h)))
    return semidirect(cyclic(n), cyclic(h), lambda a, y: pow(u, a, n)*y % n)


def small_counts(group):
    """Build the Cayley table, check the group axioms and count by two methods."""
    X, f = group
    n = len(X)
    index = {x: j for j, x in enumerate(X)}
    require(n == len(index) and n > 0)
    T = [[index[f(x, y)] for y in X] for x in X]
    I = range(n)
    require(all(T[0][j] == j == T[j][0] for j in I))
    inv = [r.index(0) for r in T]
    require(all(T[inv[j]][j] == 0 for j in I))
    for r in T:
        for j in I:
            require(T[r[j]] == [r[b] for b in T[j]], 'associativity')
    pending = set(I)
    sizes = []
    while pending:
        x = min(pending)
        orbit = {T[T[y][x]][inv[y]] for y in I}
        require(x in orbit and orbit <= pending)
        pending.difference_update(orbit)
        sizes.append(len(orbit))
    k = len(sizes)
    pairs = sum(T[x][y] == T[y][x] for x in I for y in I)
    require(n*k == pairs and n == sum(sizes))
    if n % 2:
        require((n-k) % 16 == 0)
    return n, k, sizes.count(1)


def split_count(order, k0, modules, intersections):
    """k of (product M_i) semidirect H, actions free outside their kernels.

    intersections[mask] is (index in H, class count) of intersection of kernels.
    """
    classes = k0
    for s in range(1, 1 << len(modules)):
        index, k = intersections[s]
        size = prod(n-1 for i, n in enumerate(modules) if s >> i & 1)
        classes += exact(size, index)*k
    return order * prod(modules), classes


def examples():
    yield 'cyclic', cyclic(9), (9, 9, 9)
    for p in (3, 5):
        yield 'Heisenberg', heisenberg(p), (p**3, p*p+p-1, p)
    for n, h, u in [(7, 3, 2), (13, 3, 3), (19, 3, 7), (11, 5, 3), (19, 9, 4)]:
        k = h+exact(n-1, h)
        require(split_count(h, h, [n], {1: (h, 1)}) == (n*h, k))
        yield 'Frobenius', frobenius(n, h, u), (n*h, k, 1)
    yield 'product', direct(frobenius(7, 3, 2), cyclic(3)), (63, 15, 3)
    for p in (3, 5, 7):
        def act(a, v, p=p):
            x, y = v
            for _ in range(a):
                x, y = -y % p, (x-y) % p
            return x, y
        f = gcd(3, p)
        yield 'matrix', semidirect(vectors(p, 2), cyclic(3), act), (
            p*p*3, exact(p*p+8*f, 3), f)
    yield 'wreath', semidirect(vectors(3, 3), cyclic(3),
                                lambda a, v: v[a:]+v[:a]), (81, 17, 3)
    h = heisenberg(3)
    g = semidirect(cyclic(7), h, lambda a, y: pow(2, a[0], 7)*y % 7)
    yield 'nonabelian H', g, (*split_count(27, 11, [7], {1: (3, 9)}), 3)


def run_small():
    checked = 0
    for label, group, expected in examples():
        actual = small_counts(group)
        require(actual == expected, (label, actual, expected))
        checked += 1
    try:
        frobenius(9, 3, 4)
    except AssertionError:
        pass
    else:
        raise AssertionError('fixed points ignored')
    print(f'PASS {checked} Cayley tables, conjugation orbits, commuting pairs and centers')
    print('PASS negative control, nonfree C3 action on C9 rejected')



# Outer approximation to class numbers. All orders passed here are odd.
# See PROOF.md, sections 1 through 4, for the reasons these are supersets.

@cache
def factors(n):
    require(n >= 1 and n % 2 == 1, n)
    result = {}
    p = 3
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 2
    if n > 1:
        result[n] = 1
    return result


@cache
def divisors(n):
    parts = [[p**i for i in range(a+1)] for p, a in factors(n).items()]
    return tuple(sorted(prod(x) for x in product(*parts)))


def bound(n, p):
    """Class count upper bound for a nonabelian group of least prime p."""
    return n * (p*p+p-1) // (p**3)


def arrows(n, k):
    """Potential prime actions consistent with commuting probability >= k/n."""
    return {(p, q) for p in factors(n) for q, a in factors(n).items()
            if p != q for j in range(1, a+1)
            if (q**j-1) % p == 0 and k*(p*p)*q**j <= n*(q**j+p*p-1)}


def forced_small(n, graph):
    sources = {p for p, q in graph}
    return sorted((p for p, a in factors(n).items() if a <= 2 and p not in sources),
                  reverse=True)


@cache
def counts(n):
    """Superset for groups of order n, with no restriction on gcd(n,k)."""
    if n == 1:
        return frozenset([1])
    primes = factors(n)
    forced = forced_small(n, arrows(n, 0))
    if forced:
        p = forced[0]
        return sylow_counts(n, p)
    candidates = range(n % 16, bound(n, min(primes))+1, 16)
    if len(primes) == 1:
        return frozenset([n, *candidates])
    # A nilpotent group is a product of its Sylow subgroups.
    nil = {prod(row) for row in product(*(counts(p**a) for p, a in primes.items()))}
    return frozenset(nil | {k for k in candidates if arrows(n, k)})


@cache
def lift(h, d, c):
    """Possible k(H) given |H|=h, H/K cyclic of order d, k(K)=c."""
    if d == 1:
        return frozenset([c])
    result = counts(h)
    for r in factors(d):
        t = h // r
        lower = lift(t, d//r, c)
        if t % r:
            fixed = {f for u in divisors(t) if (t-u) % r == 0 for f in counts(u)}
        step = set()
        for a in lower:
            for f in (fixed if t % r else range(1, a+1, 2)):
                if f <= a and (a-f) % r == 0:
                    step.add(exact(a+(r*r-1)*f, r))
        result = result.intersection(step)
    return result


def single(h, x):
    """One free action modulo a kernel. Rows are (k, image size, k(H), k(K))."""
    for d in divisors(gcd(h, x-1)):
        for c in counts(h//d):
            for w in lift(h, d, c):
                yield w + (x-1)//d*c, d, w, c


def double(h, x, y):
    """Two free actions. Rows are (k, d,e,z, w,a,b,c) in the paper's notation."""
    for d in divisors(gcd(h, x-1)):
        for e in divisors(gcd(h, y-1)):
            if x == y and e < d:
                continue  # equal-sized summands can be interchanged
            for z in divisors(gcd(h, d*e)):
                if z % d or z % e:
                    continue
                for c in counts(h//z):
                    for a in lift(h//d, z//d, c):
                        for b in lift(h//e, z//e, c):
                            for w in lift(h, d, a) & lift(h, e, b):
                                k = w + (x-1)//d*a + (y-1)//e*b + (x-1)*(y-1)//z*c
                                yield k, d, e, z, w, a, b, c


@cache
def sylow_counts(n, p):
    """Class-number superset under normality of a Sylow subgroup of size p or p^2."""
    x = p**factors(n)[p]
    require(x in (p, p*p))
    h = n // x
    values = {row[0] for row in single(h, x)}
    if x == p*p:
        values.update(row[0] for row in double(h, p, p))
    return frozenset(values)


def passes_graph(n, k, graph):
    require(gcd(n, k) == 1)
    incident = {x for edge in graph for x in edge}
    return all(p in incident or (a >= 3 and k <= bound(n, p))
               for p, a in factors(n).items())


def passes_sylow(n, k, graph):
    return all(k in sylow_counts(n, p) for p in forced_small(n, graph))


def sieve(delta):
    """Only for a positive power of two divisible by 16."""
    require(delta >= 16 and (delta & (delta-1)) == 0)
    first = delta + 1 + (3 - (delta+1)) % 6
    orders = range(first, 27*delta//16+1, 6)
    after_graph = 0
    survivors = []
    for n in orders:
        k = n-delta
        graph = arrows(n, k)
        if not passes_graph(n, k, graph):
            continue
        after_graph += 1
        if passes_sylow(n, k, graph):
            survivors.append(n)
    return len(orders), after_graph, survivors


def positive_controls():
    """Witnesses in Table 1 of Ferudun (2026), rechecked arithmetically."""
    def frob_pair(h, n):
        # A field of each indicated size has a cyclic multiplicative group.
        require(n > 1 and all((p**e-1) % h == 0 for p, e in factors(n).items()))
        return h*n, h+exact(n-1, h)

    def combine(pair, other):
        return pair[0]*other[0], pair[1]*other[1]

    for j in range(14):
        if j == 6:
            # F3^2 with the matrix in examples() and an order-three action on C43.
            require(frob_pair(3, 43) == (129, 17))
            n, k = 3*9*43, exact(9*43+8*3, 3)
        elif j == 8:
            n, k = combine(frob_pair(3, 7), frob_pair(3, 67))
        elif j == 10:
            n, k = combine((81, 17), frob_pair(5, 41))
        else:
            n, k = frob_pair(3, 1+6*(1 << j))
        require(n-k == (16 << j), (j, n, k))
        require(n in sieve(16 << j)[2], ('lost witness', j, n, k))
    print('PASS all 14 known exponents 0 through 13 survive the full sieve')

def verify_action_sum():
    def on_heisenberg(a, point):
        # The determinant-one matrix [[0,-1],[1,-1]] preserves z - xy/2.
        x, y, z = point
        s = (z - 3*x*y) % 5
        for _ in range(a):
            x, y = -y % 5, (x-y) % 5
        return x, y, (s+3*x*y) % 5

    tests = [
        (heisenberg(5), cyclic(3), on_heisenberg, (375, 23, 5)),
        (vectors(7, 2), vectors(3, 2),
         lambda a, v: tuple(x*pow(2, i, 7) % 7 for i, x in zip(a, v)), (441, 25, 1)),
        (cyclic(7), heisenberg(3), lambda a, v: pow(2, a[0], 7)*v % 7, (189, 29, 3)),
    ]
    for p, h, action, expected in tests:
        group = semidirect(p, h, action)
        actual = small_counts(group)
        require(actual == expected, actual)
        total = 0
        for u, v in product(h.elements, repeat=2):
            if h.mul(u, v) != h.mul(v, u):
                continue
            fixed = [x for x in p.elements if action(u, x) == x == action(v, x)]
            total += exact(sum(p.mul(x, y) == p.mul(y, x)
                               for x, y in product(fixed, repeat=2)), len(fixed))
        require(total == actual[1]*len(h.elements))
    print('PASS 3 coprime action sums against full Cayley tables')


D = 2**18
EXPECTED = [263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475]


def fixed9(b, w):
    """Fixed counts (subgroup of order 3, whole C9) on b classes."""
    return {(f, g) for f in range(1, b+1, 2) for g in range(1, f+1, 2)
            if (b-f) % 9 == (f-g) % 3 == 0 and b+8*f+72*g == 9*w}


def fixed_prime(b, w, p):
    return exact(p*w-b, p*p-1)


def double_rows(n, p, q):
    require(p in forced_small(n, arrows(n, n-D)) and q in forced_small(n, arrows(n, n-D)))
    return {r[1:] for r in double(exact(n, p*q), p, q) if r[0] == n-D}


def check_two_actions():
    n = 263169
    require(all(row[0] != n-D for row in single(729, 19**2)))
    rows = double_rows(n, 19, 19)
    require(rows == {
        (3, 9, 9, 73, 51, 17, 17),
        (3, 9, 27, 73, 99, 17, 27),
        (3, 9, 27, 233, 99, 33, 11),
        (3, 9, 27, 41, 83, 81, 27),
        (3, 9, 27, 41, 99, 33, 27),
        (3, 9, 27, 137, 67, 81, 27),
        (3, 9, 27, 137, 83, 33, 27),
    }, rows)
    for d, e, z, w, a, b, c in rows:
        if not fixed9(b, w):
            continue
        if fixed_prime(a, w, d) < z//d:
            continue  # inflated linear characters from A/C
        require(z//d == 9 and c == 729//z == 27)
        for f, g in fixed9(c, a):
            # For an abelian C, |(x-1)C| = 3 forces x^3 = 1 on C.
            require(g == 9 and f != 27)
    n = 263655
    require(double_rows(n, 7, 31) == {(3, 3, 9, 31, 85, 21, 55)})
    require(n//(7*31*9) == 135 and not arrows(135, 0))
    require(fixed_prime(55, 21, 3) == 1 < 5 and (5-1) % 3 != 0)
    n = 269325
    require(double_rows(n, 7, 19) == {(3, 3, 9, 233, 99, 675, 225)})
    require(n//(7*19*3) == 675)
    require(fixed_prime(675, 233, 3) == 3 < fixed_prime(225, 99, 3) == 9)
    print('PASS two-action residuals 263169, 263655, 269325')


def gl_part(q, rank, p):
    """p-part of |GL(rank,q)|, p distinct from q."""
    require(p != q)
    m = prod(q**j-1 for j in range(1, rank+1))
    v = 1
    while m % p == 0:
        m //= p
        v *= p
    return v


def possible_centers(n, s):
    """Orders of fixed subgroups for a nontrivial automorphism of prime order s."""
    return {u for u in divisors(n) if u < n and (n-u) % s == 0}


def cube5_with_3(m):
    """Group of order 125*m with normal Sylow 5, where m is a power of 3."""
    require(gl_part(5, 3, 3) == 3 and possible_centers(125, 3) == {5})
    for a in counts(m):
        for b in (29, 125):
            yield a*b
            for c in counts(m//3):
                yield 5*a + (b-5)//3*c


def check_other_residuals():
    n = 266625
    require(79 in forced_small(n, arrows(n, n-D)))
    require({r[1:] for r in single(n//79, 79) if r[0] == n-D} == {(3, 191, 165)})
    require((5, 3) not in arrows(3375, 0))
    require(191 not in set(cube5_with_3(27)))

    n = 268119
    require(n == 9*31**3 and arrows(n, n-D) == {(3, 31)})
    residues = {(8*a+72*b) % 31 for a, b in product(range(2), repeat=2)}
    residues |= {(8*a+48*b) % 31 for a in range(5) for b in range(2)}
    require({(9*(n-D)-c) % 31 for c in (0, -1)} == {21, 22})
    require(residues.isdisjoint([21, 22]))

    n = 299475
    require(n == 9*25*11**3 and arrows(n, n-D) == {(3, 5), (5, 11)})
    require(n-D > bound(n, 11) and (5, 3) not in arrows(225, 0))
    require(gl_part(5, 2, 3) == 3 < 9)
    print('PASS residuals 266625, 268119, 299475')

    n = 264627
    k = n-D
    require(n == 3**7*11**2 and k == 2483)
    require(gl_part(11, 2, 3) == 3)
    require(not any(121*c <= 3*k and k <= 43*c for c in range(729 % 16, 730, 16)))
    require(gl_part(3, 7, 11) == 121 and (3**5-1) % 121 == 0)
    require(possible_centers(3**7, 11) == {9})
    require(3**7 + (121**2-1)*9 < 121*k)

    n = 273375
    k = n-D
    require(n == 3**7*5**3 and k == 11231)
    require(k not in set(cube5_with_3(3**7)))
    require(gl_part(3, 7, 5) == 5 < 25 and gl_part(5, 2, 3) == 3)
    require(possible_centers(3**7, 5) == {27} and possible_centers(3**6, 5) == {9})
    require(possible_centers(25, 3) == {1})
    require((5, 3) not in arrows(3*125, 0))
    require(all(k % 5 != (s-5)*f % 5 for s in (29, 125) for f in (11, 27)))
    require(729*25 + 8*729 + 24*9*25 + 192*9 == 31185 < 15*k)
    print('PASS mixed Sylow residuals 264627, 273375')


def check_index_three():
    for j, p in ((14, 5), (34, 5), (64, 29)):
        for f, prime in ((1, p), (3, 11)):
            x = 1+((3//f) << (j+1))
            require(factors(prime) == {prime: 1} and prime % 3 == 2)
            require(x % prime == 0 and x % (prime*prime) != 0, (j, f, x))
    print('PASS index-three obstructions for 14, 34, 64')


def main():
    run_small()
    verify_action_sum()
    positive_controls()
    check_index_three()
    before, mid, last = sieve(D)
    require((before, mid, last) == (30037, 1727, EXPECTED), (before, mid, last))
    print(f'PASS D={D}, {before} orders, {mid} after action bounds, {len(last)} residuals')
    check_two_actions()
    check_other_residuals()
    print('PASS 20.52 finite sieve and residual arithmetic, m=16384 excluded by PROOF.md')


if __name__ == '__main__':
    main()
