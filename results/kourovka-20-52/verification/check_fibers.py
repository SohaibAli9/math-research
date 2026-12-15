#!/usr/bin/env python3
"""Check j=34,64 by literal enumeration of groups of order 177147 and 59049."""
from array import array
from itertools import product
import json
from pathlib import Path

from extensions import build, normal_forms
from verify import exact, require


def group_data(record):
    signature, database_index, orders, powers, images, maps = record
    table, _ = build(orders, powers, images)
    labels = [[sum(a*b for a,b in zip(w,v)) % 3 for w in normal_forms(orders)]
              for v in maps]
    return table, labels


def rotation():
    # (1-omega)^4 generates (9). Multiplication by omega in the basis (1,omega).
    elements = list(product(range(9), range(9), range(3)))
    table = []
    for a,b,i in elements:
        row = array("H")
        for x,y,j in elements:
            for _ in range(i):
                x,y = -y,x-y
            row.append(((a+x) % 9)*27 + ((b+y) % 9)*3 + (i+j) % 3)
        table.append(row)
    return table, [j for x,y,j in elements]


def conjugations(table, elements):
    out = []
    for g in elements:
        inv = table[g].index(0)
        out.append([table[h][inv] for h in table[g]])
    return out


def orbit_count(A, B, active, expected):
    m = len(B)
    size = len(active)
    require(active.count(1) == expected and active[0] == 1)
    # Choose generators by successively closing known elements under multiplication.
    flags = bytearray(size)
    flags[0] = 1
    subgroup = [0]
    gens = []
    for g in range(size):
        if not active[g] or flags[g]:
            continue
        gens.append(divmod(g,m))
        i,j = gens[-1]
        new = []
        for v in subgroup:
            x,y = divmod(v,m)
            h = A[i][x]*m + B[j][y]
            if not flags[h]:
                flags[h] = 1
                new.append(h)
        # Iterating a growing list visits every newly reached element.
        for v in new:
            x,y = divmod(v,m)
            for a,b in gens:
                h = A[a][x]*m + B[b][y]
                if not flags[h]:
                    flags[h] = 1
                    new.append(h)
        subgroup.extend(new)
    require(flags == active and len(subgroup) == expected)
    CA = conjugations(A, (a for a,b in gens))
    CB = conjugations(B, (b for a,b in gens))
    transitions = list(zip(CA, CB))
    classes = total = 0
    for v in subgroup:
        if not flags[v]:
            continue
        classes += 1
        flags[v] = 0
        orbit = [v]
        for w in orbit:
            x,y = divmod(w,m)
            for a,b in transitions:
                h = a[x]*m + b[y]
                require(active[h])
                if flags[h]:
                    flags[h] = 0
                    orbit.append(h)
        total += len(orbit)
    require(total == expected and not any(flags))
    return classes


def run():
    data = json.loads(Path(__file__).with_name("extensions.json").read_text())
    records = {tuple(r[0]):r for r in data["profiles"]}
    for j in (34,64):
        entry = next(r for r in data["fibers"] if r[0] == j)
        _, base, norm, second = entry
        A,(phi1,phi2) = group_data(records[tuple(base)])
        if j == 34:
            require(second == ["G",243,19,33])
            B,(psi,) = group_data(records[tuple(second[1:])])
        else:
            require(second == ["Y",1,0,4])
            B,psi = rotation()
        matched = bytearray(int(t == v) for t in phi2 for v in psi)
        kernel = bytearray(int(t == v and w == 0) for t,w in zip(phi2,phi1) for v in psi)
        k = orbit_count(A, B, matched, 3**11)
        a = orbit_count(A, B, kernel, 3**10)
        require((k,a) == ((779,873) if j == 34 else (3371,1545)))
        require(norm[0] == "Y" and norm[3] == 0)
        x = norm[1]**2+3*norm[2]**2
        require(3**11*x - k - exact(x-1,3)*a == 16 << j)
        print(f"PASS j={j}, literal orbits on 177147 and 59049 elements, k={k} and {a}")


if __name__ == "__main__":
    run()
