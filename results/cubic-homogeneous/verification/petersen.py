#!/usr/bin/env python3
"""Independent unrestricted rejection of G(7,2) by colouring two rings.

No quotient solver and no graph library are used. A first occurrence may
always take the next free name regardless of the eventual palette size.
"""


def normalize(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def outer(word=()):
    if len(word) == 7:
        if word[0] != word[-1]:
            yield word
        return
    for value in range(max(word, default=-1) + 2):
        if not word or word[-1] != value:
            yield from outer(word + (value,))


def canonical(word):
    return min(normalize(w[i:] + w[:i]) for w in (word, word[::-1]) for i in range(7))


def inner(a, b=()):
    i = len(b)
    if i == 7:
        if all(b[j] != b[j - 2] for j in range(7)):
            yield b
        return
    x, y = a[i - 1], a[(i + 1) % 7]
    allowed = {x, y} if x != y else set(range(max(a + b) + 2)) - {x, a[i]}
    for z in sorted(allowed):
        if i >= 2 and b[i - 2] == z:
            continue
        yield from inner(a, b + (z,))


def run():
    cycles = sorted({canonical(word) for word in outer()})
    count = 0
    for a in cycles:
        for b in inner(a):
            count += 1
            if all(len({a[i], b[i - 2], b[(i + 2) % 7]}) == 2 for i in range(7)):
                raise AssertionError((a, b))
    if len(cycles) != 20 or count == 0:
        raise AssertionError("incomplete enumeration")
    print(
        f"PASS G(7,2): {len(cycles)} outer patterns, "
        f"{count} proper inner extensions satisfying outer constraints, zero solutions"
    )


if __name__ == "__main__":
    run()
