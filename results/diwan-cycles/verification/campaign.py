#!/usr/bin/env python3
"""Feed graph families to search.cpp and recheck all SAT outputs independently."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import verify


def pairs(n):
    return set(combinations(range(n), 2))


def cyclic(n, steps):
    return {(x, y) for x, y in pairs(n) if min(y - x, n + x - y) in steps}


def decode(line):
    n = ord(line[0]) - 63
    if not 1 <= n < 63:
        raise ValueError("need a short graph6 record")
    bits = "".join(f"{ord(ch) - 63:06b}" for ch in line[1:])
    if len(bits) != 6 * ((n * (n - 1) // 2 + 5) // 6):
        raise ValueError(line)
    edges = {
        (x, y) for y in range(n) for x in range(y) if bits[y * (y - 1) // 2 + x] == "1"
    }
    return n, edges


def connected_order(n, edges):
    """Choose a dense prefix. Avoid using any symmetry except in search.cpp."""
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    best = None
    for z in range(n):
        order = [z]
        left = set(range(n)) - {z}
        score = []
        while left:
            x = max(left, key=lambda x: (len(adj[x] - left), len(adj[x]), -x))
            score.append(len(adj[x] - left))
            left.remove(x)
            order.append(x)
        if min(score) == 0:
            raise ValueError("disconnected input")
        if best is None or score > best[0]:
            best = score, order
    inv = {x: i for i, x in enumerate(best[1])}
    return {tuple(sorted((inv[x], inv[y]))) for x, y in edges}


def cases(family, k, n, geng):
    if family == "base":
        for t in (k + 1, k + 2):
            yield f"K{t}", t, pairs(t)
        t = 2 * (k + 1)
        yield f"K{k + 1},{k + 1}", t, {(x, y) for x, y in pairs(t) if (x + y) % 2}
    elif family == "clique":
        yield f"K{k + 2}", k + 2, pairs(k + 2)
    elif family == "bipartite":
        t = 2 * (k + 1)
        yield f"K{k + 1},{k + 1}", t, {(x, y) for x, y in pairs(t) if (x + y) % 2}
    elif family == "minimal":
        # Maximal complements of maximum degree d have every pair of
        # unsaturated vertices adjacent. These vertices form a clique of
        # order <= d and each of them has deficit <= d. Hence 2m >= nd-d^2.
        d = n - k - 2
        if d < 0 or n > 2 * k + 3:
            raise ValueError("need k+2 <= n <= 2k+3 to guarantee connectedness")
        lo = max(0, (n * d - d * d + 1) // 2)
        args = [geng, "-q", f"-D{d}", str(n), f"{lo}:{n * d // 2}"]
        with subprocess.Popen(args, text=True, stdout=subprocess.PIPE) as p:
            for line in p.stdout:
                code = line.strip()
                order, missing = decode(code)
                if order != n:
                    raise ValueError(code)
                deg = [0] * n
                for u, v in missing:
                    deg[u] += 1
                    deg[v] += 1
                if max(deg) > d:
                    raise ValueError("bad maximum degree")
                if all(
                    e in missing
                    for e in combinations([u for u in range(n) if deg[u] < d], 2)
                ):
                    yield code, n, connected_order(n, pairs(n) - missing)
            if p.wait():
                raise RuntimeError(f"geng exited with {p.returncode}")
    elif family == "cyclic":
        d = k + 1
        for r in range(k + 2, n + 1):
            if d * r % 2:
                continue
            for s in combinations(range(1, (r + 1) // 2), d // 2):
                steps = list(s) + ([r // 2] if d % 2 else [])
                try:
                    e = connected_order(r, cyclic(r, steps))
                except ValueError:
                    continue
                yield "Cay(%d;%s)" % (r, ",".join(map(str, steps))), r, e
    elif family == "bipartite-regular":
        # Representatives of connected regular bipartite graphs via geng.
        with subprocess.Popen(
            [geng, "-qcb", f"-d{k + 1}", f"-D{k + 1}", str(n)],
            text=True,
            stdout=subprocess.PIPE,
        ) as p:
            for line in p.stdout:
                code = line.strip()
                r, edges = decode(code)
                yield code, r, connected_order(r, edges)
            if p.wait():
                raise RuntimeError(f"geng exited with {p.returncode}")


def run(exe, k, n, edges, cap, canonical=False):
    arg = f"{k} {n} {len(edges)} {cap}\n" + "".join(
        f"{u} {v}\n" for u, v in sorted(edges)
    )
    command = [exe] + (["--canonical"] if canonical else [])
    result = json.loads(subprocess.check_output(command, input=arg, text=True))
    if result["status"] == "SAT":
        g = verify.parse(result["graph"])
        verify.check((g.n, g.k) == (n, k), "wrong size")
        verify.check(
            {(u, v) for u in range(n) for v in g.adj[u] if u < v} == edges,
            "wrong edges",
        )
        record = verify.report(g, "both" if n <= 9 else "dp")
        verify.check(record["zero_cycles"] == 0, record)
        result["verified"] = record
    elif result["status"] not in ("UNSAT", "UNKNOWN"):
        raise ValueError("unexpected status")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "family",
        choices=[
            "base",
            "clique",
            "bipartite",
            "minimal",
            "cyclic",
            "bipartite-regular",
        ],
    )
    parser.add_argument("k", type=int)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--exe", default="./search")
    parser.add_argument("--geng", default="nauty-geng")
    parser.add_argument("--canonical", action="store_true")
    parser.add_argument(
        "--cap", type=int, default=0, help="node cap per graph, zero for exhaustive"
    )
    args = parser.parse_args()
    if args.cap < 0:
        parser.error("negative cap")
    counts = {"SAT": 0, "UNSAT": 0, "UNKNOWN": 0}
    nodes = paths = 0
    for name, n, edges in cases(args.family, args.k, args.n, args.geng):
        delta = min(sum(v in e for e in edges) for v in range(n))
        verify.check(
            delta >= args.k + 1 or (args.family == "base" and n == args.k + 1),
            (name, delta),
        )
        result = run(
            Path(args.exe).resolve(), args.k, n, edges, args.cap, args.canonical
        )
        counts[result["status"]] += 1
        nodes += result["nodes"]
        paths += result["paths"]
        print(
            json.dumps(
                dict(k=args.k, name=name, n=n, m=len(edges), delta=delta, **result),
                separators=(",", ":"),
            ),
            flush=True,
        )
        if "verified" in result and result["verified"]["counterexample"]:
            break
    if not sum(counts.values()):
        raise RuntimeError("no test cases")
    print(
        args.family,
        args.k,
        args.n,
        counts,
        "nodes",
        nodes,
        "paths",
        paths,
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
