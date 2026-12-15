"""Job partition and driver for search137 (Erdos 137, k = 3, odd centres).

Usage:
  python3 run.py jobs K                 print the job list
  python3 run.py sample K WORKERS N     time N random jobs per group, estimate total CPU
  python3 run.py run K WORKERS LOGDIR   run every job (reusing finished logs), merge hits

A job is (family, K, al, ah, bl, bh, jj, nj).  For each family the b-intervals
are consecutive from 1 to floor(2^(K/6)); within each b-interval the a-blocks
cover 1..amax without gaps, and the j-residues 0..nj-1 are all present.
verify.py re-checks this partition from the log file names.
"""
if not __debug__:
    raise RuntimeError("assertions required")
import concurrent.futures as cf
import os
import random
import subprocess as sp
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = Path(os.environ.get("SEARCH137_BIN", HERE.parent / "bench" / "search137"))


def bmax(K):
    b = int(round(2 ** (K / 6)))
    while b ** 6 > 2 ** K:
        b -= 1
    while (b + 1) ** 6 <= 2 ** K:
        b += 1
    return b


def amax(fam, bh):
    # family A: 3a^2 <= 4b ; family B: 3a^2 <= b
    a = 1
    lim = 4 * bh if fam == "A" else bh
    while 3 * (a + 1) ** 2 <= lim:
        a += 1
    return a


def jobs(K):
    top = bmax(K)
    out = []
    for fam in ("A", "B"):
        # (bl, bh, number of j-residues, a-block size or None)
        plan = [(1, 1, 256, None), (2, 16, 64, None), (17, 128, 32, None), (129, 1024, 32, None),
                (1025, 8192, 4, 4), (8193, 65536, 1, 4), (65537, 524288, 1, 8), (524289, top, 1, 16)]
        for bl, bh, nj, blk in plan:
            bh = min(bh, top)
            if bl > bh:
                continue
            am = amax(fam, bh)
            if blk is None:
                blocks = [(1, am)]
            else:
                blocks = [(al, min(al + blk - 1, am)) for al in range(1, am + 1, blk)]
            for al, ah in blocks:
                for jj in range(nj):
                    out.append((fam, K, al, ah, bl, bh, jj, nj))
    return out


def name(job):
    return "-".join(map(str, job))


def run_job(job, logdir=None):
    log = Path(logdir) / (name(job) + ".txt") if logdir else None
    if log and log.is_file():
        data = log.read_text()
        tm = 0.0
    else:
        # tm = CPU seconds (user + sys) of the child, robust against a loaded machine
        r = sp.run(["/usr/bin/time", "-f", "CPU %U %S", str(BIN), *map(str, job)], text=True,
                   stdout=sp.PIPE, stderr=sp.PIPE, check=True)
        data = r.stdout
        cpu = [l for l in r.stderr.splitlines() if l.startswith("CPU ")]
        assert len(cpu) == 1, r.stderr[-500:]
        tm = sum(map(float, cpu[0].split()[1:]))
        if log:
            tmp = log.with_suffix(".tmp")
            tmp.write_text(data)
            os.replace(tmp, log)
    lines = data.splitlines()
    assert lines[-1].startswith("passed "), (job, lines[-1:])
    nhits = int(lines[-1].split()[1])
    rows = [l for l in lines[:-1] if l.startswith("hit ")]
    assert len(rows) == nhits == len(lines) - 1, job
    return rows, tm


def main():
    cmd, K = sys.argv[1], int(sys.argv[2])
    J = jobs(K)
    if cmd == "jobs":
        for j in J:
            print(name(j))
        print(len(J), "jobs", file=sys.stderr)
    elif cmd == "sample":
        workers, per = int(sys.argv[3]), int(sys.argv[4])
        groups = {}
        for j in J:
            groups.setdefault((j[0], j[4], j[5]), []).append(j)
        random.seed(137)
        sample = []
        for k, v in groups.items():
            sample += random.sample(v, min(per, len(v)))
        with cf.ThreadPoolExecutor(workers) as ex:
            res = dict(zip(sample, ex.map(lambda j: run_job(j)[1], sample)))
        tot = 0
        for k, v in groups.items():
            ts = [res[j] for j in v if j in res]
            est = sum(ts) / len(ts) * len(v)
            tot += est
            print(k, len(v), "jobs, mean %.2fs, max %.2fs, est %.0fs" % (sum(ts) / len(ts), max(ts), est), flush=True)
        print("estimated total CPU: %.0f s = %.2f h" % (tot, tot / 3600))
    elif cmd == "run":
        workers, logdir = int(sys.argv[3]), sys.argv[4]
        Path(logdir).mkdir(parents=True, exist_ok=True)
        # smallest b first (the large-b jobs are the slowest and run last)
        order = sorted(J, key=lambda j: (j[4], j[2]))
        t0 = time.monotonic()
        hits, cpu = [], 0.0
        with cf.ThreadPoolExecutor(workers) as ex:
            futs = {ex.submit(run_job, j, logdir): j for j in order}
            for i, f in enumerate(cf.as_completed(futs)):
                rows, tm = f.result()
                cpu += tm
                hits += rows
                print(i + 1, len(J), name(futs[f]), len(rows), round(tm, 2), round(cpu, 1),
                      round(time.monotonic() - t0, 1), flush=True)
        (HERE.parent / ("hits-K%d.txt" % K)).write_text("".join(h + "\n" for h in sorted(hits)))
        print("success", len(hits), len(set(hits)), round(cpu, 1), round(time.monotonic() - t0, 1))
    else:
        raise SystemExit("unknown command")


if __name__ == "__main__":
    main()
