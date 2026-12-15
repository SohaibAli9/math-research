#!/usr/bin/env python3
"""Exhaustive relation checks for CACTUS.md. All alphabets have fixed size."""

from collections import deque
from functools import cache
from itertools import permutations, product

from verify import check

C = range(4)
PAIRS = tuple(permutations(C, 2))
IDENTITY = tuple(1 << j for j in range(12))
ALL = (1 << 12) - 1


# Every bit of a menu describes (child colour, parent colour) in that order.
def menu(predicate):
    return sum(1 << j for j, (x, b) in enumerate(PAIRS) if predicate(x, b))


X = tuple(menu(lambda x, b, i=i: x == i) for i in C)
L = tuple(menu(lambda x, b, i=i: b != i) for i in range(2))
FLEX = menu(lambda x, b: x >= 2)
OPEN = ALL
BINARY = menu(lambda x, b: b < 2)
SOFT = L + (FLEX, OPEN)


@cache
def legal(k, b):
    return tuple(x for j, (x, y) in enumerate(PAIRS) if b == y and k >> j & 1)


def node(p, q):
    # Generate the actual menu for a rooted node with these two child menus.
    return menu(
        lambda x, b: any(len({s, t, b}) == 2 for s in legal(p, x) for t in legal(q, x))
    )


@cache
def transition(k):
    # On a cycle, one step sends (a,b) to (b,c) using this side menu.
    return tuple(
        sum(
            1 << j
            for j, (u, c) in enumerate(PAIRS)
            if u == b and any(len({a, c, x}) == 2 for x in legal(k, b))
        )
        for a, b in PAIRS
    )


def covers(actual, promised):
    # Pointwise implication for every proper choice of the two other neighbours.
    return all(not p & ~a for a, p in zip(transition(actual), transition(promised)))


def edge_tests():
    for i in range(2):
        check(covers(node(X[i], X[i]), L[i]), "equal leaves")
        check(covers(node(X[i], X[1 - i]), BINARY), "unequal leaves")
        for t in SOFT:
            if t == FLEX:
                check(covers(node(t, X[i]), L[1 - i]), "signed token")
            else:
                check(any(covers(node(t, X[i]), q) for q in (OPEN, FLEX)), "one fixed")
            check(
                any(x != i and any(z != i for z in legal(t, x)) for x in C), "tree root"
            )
    for p, q in product(SOFT, repeat=2):
        check(any(covers(node(p, q), w) for w in (OPEN, FLEX)), "two soft")
    print("PASS cactus tree rules")


def image(a, word):
    answer = 0
    while word:
        bit = word & -word
        answer |= a[bit.bit_length() - 1]
        word ^= bit
    return answer


def append(a, k):
    b = transition(k)
    return tuple(image(b, word) for word in a)


def closes(a):
    return any(z >> i & 1 for i, z in enumerate(a))


def parent(a):
    # The walk along the nonroot vertices starts on (x,u) and ends
    # on (v,x), where x is the root colour. Test the final triple directly.
    return menu(
        lambda x, b: any(
            len({u, v, b}) == 2 and a[i] >> j & 1
            for i, (y, u) in enumerate(PAIRS)
            if y == x
            for j, (v, z) in enumerate(PAIRS)
            if z == x
        )
    )


def explore(start, edges):
    seen = {start}
    q = deque([start])
    while q:
        s = q.popleft()
        for t in edges(*s):
            if t not in seen:
                seen.add(t)
                q.append(t)
    return len(seen)


def literals():
    # Up to a global permutation, each new colour is the next unused integer.
    def edges(a, used, length):
        for i in range(min(used + 1, 4)):
            b = append(a, X[i])
            names = max(used, i + 1)
            if length >= 2 and names > 1:
                check(closes(b), "nonconstant word on a cycle")
            yield b, names, min(2, length + 1)

    def tested(*s):
        a, used, length = s
        if length >= 2:
            h = parent(a)
            check(all(covers(h, X[i]) for i in range(used)), "pass any literal")
        yield from edges(*s)

    return explore((IDENTITY, 0, 0), tested)


def soft_cycles():
    # A cycle with no literal child. The uniform marker is lost on the first
    # non-leaf or first difference between leaf markers. The root is omitted.
    def edges(a, marker, length):
        if length >= 2:
            h = parent(a)
            check(covers(h, marker if marker in L else OPEN), "soft cycle")
        for k in SOFT:
            mark = k if k in L and (not length or marker == k) else 0
            yield append(a, k), mark, min(length + 1, 2)

    return explore((IDENTITY, 0, 0), edges)


def released_cycles(root):
    # A single released pair with different colours gives BINARY at one slot.
    # A nonroot cycle in a chain of paired leaves has only L and OPEN elsewhere.
    # A root cycle can have arbitrary soft and binary literal inputs elsewhere.
    alphabet = L + (OPEN,) if not root else SOFT + X[:2]

    def edges(a, seen, length):
        if not root and seen and length >= 2:
            check(covers(parent(a), OPEN), "released branch")
        for k in alphabet + (() if seen else (BINARY,)):
            b = append(a, k)
            active = seen or k == BINARY
            if root and active and length >= 2:
                check(closes(b), "released terminal on root cycle")
            yield b, active, min(length + 1, 2)

    return explore((IDENTITY, False, 0), edges)


def run():
    edge_tests()
    counts = (literals(), soft_cycles(), released_cycles(False), released_cycles(True))
    print("PASS cactus cycle automata, reachable states", counts, flush=True)


if __name__ == "__main__":
    run()
