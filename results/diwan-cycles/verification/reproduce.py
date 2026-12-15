#!/usr/bin/env python3
"""Build and run the independent finite calculations on a single CPU worker."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

import campaign
import compare
import cover
import coverage
import verify

BASE = Path(__file__).resolve().parent
EXPECTED = {
    3: "PASS k=3 states=234 stars=4454 hitsets=1688 resets=220 signatures=0 cache_hits=0 max_depth=3 max_width=5",
    4: "PASS k=4 states=16052113 stars=1675191923 hitsets=727589251 resets=49052 signatures=49052 cache_hits=167920 max_depth=19 max_width=8",
}


def build(dest, names):
    if "uniform" in names or "tail_symbolic" in names:
        header = BASE / "abelian.hpp"
        print(
            "abelian.hpp",
            "sha256",
            hashlib.sha256(header.read_bytes()).hexdigest(),
            flush=True,
        )
    for name in names:
        source = BASE / f"{name}.cpp"
        print(
            name, "sha256", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True
        )
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-march=native",
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                str(source),
                "-o",
                str(dest / name),
            ],
            check=True,
        )


def proof(dest, small=False):
    for k in (3,) if small else (3, 4):
        for exe in ("linkages", "network"):
            line = subprocess.check_output([dest / exe, str(k)], text=True).strip()
            verify.check(line == EXPECTED[k], (exe, k, line))
            print(exe, line, flush=True)
    incomplete = subprocess.run(
        [dest / "linkages", "4", "5"], text=True, capture_output=True
    )
    verify.check(
        incomplete.returncode != 0 and "INCOMPLETE" in incomplete.stderr,
        "node limit must not count as a proof",
    )
    print("PASS a forced early stop is rejected", flush=True)


def enumerate_hosts(dest):
    total = 0
    sizes = [(3, 8)] + [(k, n) for k in (4, 5, 6) for n in range(k + 2, 11)]
    for k, n in sizes:
        root = f"minimal-{k}-{n}"
        target = dest / f"{root}.jsonl"
        with target.open("w") as out:
            for code in (BASE / "census" / f"{root}.g6").read_text().splitlines():
                order, missing = campaign.decode(code)
                verify.check(order == n, code)
                edges = campaign.connected_order(n, campaign.pairs(n) - missing)
                delta = min(sum(x in edge for edge in edges) for x in range(n))
                verify.check(delta >= k + 1, code)
                result = campaign.run(dest / "search", k, n, edges, 0)
                verify.check(result["status"] == "UNSAT", result)
                print(
                    json.dumps(
                        dict(k=k, n=n, name=code, delta=delta, m=len(edges), **result)
                    ),
                    file=out,
                )
                total += 1
        coverage.audit(k, n, target, dest / "independent")
    print("PASS both solvers on", total, "edge-minimal graphs", flush=True)


def universal(dest):
    build(dest, ("uniform",))
    left = dest / "trace-cpp"
    right = dest / "trace-py"
    subprocess.run([dest / "uniform", left], check=True)
    subprocess.run([sys.executable, "-B", BASE / "uniform.py", right], check=True)
    compare.compare(left, right)


def last_two(dest, extended):
    names = ("tail", "five") + (("tail_symbolic",) if extended else ())
    build(dest, names)
    subprocess.run([dest / "tail"], check=True)
    subprocess.run([dest / "five"], check=True)
    subprocess.run([sys.executable, "-B", BASE / "five.py"], check=True)
    if extended:
        subprocess.run([dest / "tail_symbolic"], check=True)


def last_three(dest, odd=False, cyclic=False):
    build(dest, ("three_missing", "check_missing"))
    cover.run(dest, odd=odd, cyclic=cyclic)


def compare_five(graph, linkages):
    a = graph.read_bytes()
    b = linkages.read_bytes()
    verify.check(a == b, "modulo-five state tables disagree")
    digest = hashlib.sha256(a).hexdigest()
    verify.check(
        digest == "eb0bfa6687b3aae28c73cc76e2f8e0a75b7a1867921cdef601784e1fbfe7488a",
        "unexpected modulo-five state table",
    )
    print(
        "PASS identical modulo-five tables",
        len(a.splitlines()),
        "rows sha256",
        digest,
        flush=True,
    )


def sharp_five(dest):
    programs = ("sharp5_graph", "sharp5_linkages")
    build(dest, programs)
    graph, linkages = dest / "graph.txt", dest / "linkages.txt"
    for program, path in zip(programs, (graph, linkages)):
        subprocess.run([dest / program, path], check=True)
    compare_five(graph, linkages)


def triple_shapes():
    for r, reps in ((4, (60, 58, 54)), (3, (14, 22, 42))):
        actual = {
            sum(1 << ((u * x + c) % 6) for x in range(6) if shape >> x & 1)
            for shape in reps
            for u in (1, 5)
            for c in range(6)
        }
        expected = {p for p in range(64) if p.bit_count() == r}
        verify.check(actual == expected, ("missing triple shape", r, expected - actual))
        print("PASS rank", r, "covers", len(actual), "six-residue subsets", flush=True)


def bad_certificate(program, target):
    row = bytes([33 + a for a in [6] * 4 + [0] * 4 + [1] * 27])
    target.write_bytes(b"DIWAN6 2 0\nF" + row + b"\n")
    result = subprocess.run([program, "2", target], text=True, capture_output=True)
    verify.check(
        result.returncode != 0 and "uncovered star" in result.stderr,
        ("unexpected result on bad record", result.stdout, result.stderr),
    )
    print("PASS an uncovered all-hit star is rejected", flush=True)


def describe_table(path):
    print(
        path.name, "sha256", hashlib.sha256(path.read_bytes()).hexdigest(), flush=True
    )


def order_four(dest):
    build(dest, ("four", "check4"))
    for group in ("cyclic", "klein"):
        target = dest / f"{group}.tbl"
        subprocess.run([dest / "four", group, target], check=True)
        describe_table(target)
        subprocess.run([dest / "check4", group, target], check=True)


def sharp_six(dest, extended):
    build(dest, ("six", "check6"))
    triple_shapes()
    bad_certificate(dest / "check6", dest / "invalid.tbl")
    cases = [(4, False), (3, False), (2, False)]
    if extended:
        cases.extend([(0, False), (2, True)])
    for mode, subgroup in cases:
        name = f"mode-{mode}" + ("-subgroup" if subgroup else "") + ".tbl"
        target = dest / name
        args = ["subgroup"] if subgroup else []
        subprocess.run([dest / "six", str(mode), target, *args], check=True)
        describe_table(target)
        subprocess.run([dest / "check6", str(mode), target], check=True)


def order_seven_shapes():
    for r, reps in ((5, (62,)), (4, (30, 46)), (3, (14, 22))):
        actual = {
            sum(1 << ((u * x + c) % 7) for x in range(7) if shape >> x & 1)
            for shape in reps
            for u in range(1, 7)
            for c in range(7)
        }
        expected = {p for p in range(128) if p.bit_count() == r}
        verify.check(
            actual == expected, ("missing modulo-seven shape", r, expected - actual)
        )
        print(
            "PASS rank", r, "covers", len(actual), "seven-residue subsets", flush=True
        )


def bad_seven(program, target):
    row = bytes([33 + a for a in [7] * 4 + [0] * 4 + [1] * 27])
    target.write_bytes(b"DIWAN7 2\nF" + row + b"\n")
    result = subprocess.run([program, "2", target], text=True, capture_output=True)
    verify.check(
        result.returncode != 0 and "uncovered star" in result.stderr,
        ("bad record accepted", result.stdout, result.stderr),
    )
    print("PASS an uncovered all-hit star is rejected", flush=True)


def sharp_seven(dest):
    build(dest, ("seven", "check7"))
    order_seven_shapes()
    bad_seven(dest / "check7", dest / "invalid7.tbl")
    for mode in (5, 4, 3, 2):
        target = dest / f"seven-{mode}.tbl"
        subprocess.run([dest / "seven", str(mode), target], check=True)
        describe_table(target)
        subprocess.run([dest / "check7", str(mode), target], check=True)


def families(dest, extended):
    for k in range(3, 10):
        for name, n, edges in campaign.cases("base", k, 0, None):
            expected = "SAT" if n == k + 1 else "UNSAT"
            result = campaign.run(dest / "search", k, n, edges, 0, canonical=True)
            verify.check(result["status"] == expected, result)
            if expected == "SAT":
                verify.check(not result["verified"]["admissible"], result)
            print("PASS", k, name, expected, "nodes", result["nodes"], flush=True)
    if extended:
        for k in (10, 11):
            n = k + 2
            result = campaign.run(
                dest / "search", k, n, campaign.pairs(n), 0, canonical=True
            )
            verify.check(result["status"] == "UNSAT", result)
            print("PASS", k, f"K{n}", "UNSAT", "nodes", result["nodes"], flush=True)
    for k, bound in ((4, 12), (5, 11)):
        total = 0
        for name, n, edges in campaign.cases("cyclic", k, bound, None):
            verify.check(
                all(sum(i in e for e in edges) == k + 1 for i in range(n)), name
            )
            result = campaign.run(dest / "search", k, n, edges, 0)
            verify.check(result["status"] == "UNSAT", result)
            total += 1
        print("PASS", total, "circulant step sets k=", k, flush=True)
    for n in (12, 14):
        codes = (
            (BASE / "census" / f"bipartite-regular-4-{n}.g6").read_text().splitlines()
        )
        for code in codes:
            order, edges = campaign.decode(code)
            verify.check(
                order == n and all(sum(i in e for e in edges) == 5 for i in range(n)),
                code,
            )
            edges = campaign.connected_order(n, edges)
            result = campaign.run(dest / "search", 4, n, edges, 0)
            verify.check(result["status"] == "UNSAT", result)
        print("PASS", len(codes), "5-regular bipartite inputs n=", n, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "mode",
        nargs="?",
        default="proof",
        choices=(
            "proof",
            "four",
            "sharp5",
            "sharp6",
            "sharp7",
            "uniform",
            "tail",
            "three-odd",
            "three-cyclic",
            "smoke",
            "census",
            "families",
            "all",
        ),
    )
    parser.add_argument(
        "--extended",
        action="store_true",
        help="also include the subgroup variant, symbolic tail check or longer clique cases as applicable",
    )
    args = parser.parse_args()
    print("Python", platform.python_version(), flush=True)
    print(
        subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
        flush=True,
    )
    with tempfile.TemporaryDirectory(prefix="diwan-check-") as temp:
        dest = Path(temp)
        if args.mode in ("proof", "smoke", "all"):
            verify.selftest()
            build(dest, ("linkages", "network"))
            proof(dest, small=args.mode == "smoke")
        if args.mode in ("uniform", "all"):
            universal(dest)
        if args.mode in ("four", "all"):
            order_four(dest)
        if args.mode in ("sharp5", "all"):
            sharp_five(dest)
        if args.mode in ("sharp6", "all"):
            sharp_six(dest, args.extended)
        if args.mode in ("sharp7", "all"):
            sharp_seven(dest)
        if args.mode in ("tail", "all"):
            last_two(dest, args.extended)
        if args.mode == "three-odd":
            last_three(dest, odd=True)
        if args.mode in ("three-cyclic", "all"):
            last_three(dest, cyclic=True)
        if args.mode in ("census", "families", "all"):
            build(dest, ("search", "independent"))
        if args.mode in ("census", "all"):
            enumerate_hosts(dest)
        if args.mode in ("families", "all"):
            families(dest, args.extended)


if __name__ == "__main__":
    main()
