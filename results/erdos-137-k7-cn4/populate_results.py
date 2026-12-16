#!/usr/bin/env python3
"""Ingest the finished Colab runs, verify them, populate results_macros.tex and rebuild paper.pdf.

One command once erdos-137-k4 and erdos-137-k6-cn4 have finished:

    python3 populate_results.py

It auto-discovers the logs (a log directory, a tarball, or several shard tarballs), then:
  1. checks that every job of each package's job list has a finished log ("passed ..." last line);
  2. runs the packages' own verifiers:
       erdos-137-k4/verify.py all K4LOG
       erdos-137-k6-cn4/verify.py all K6LOG K4LOG K3_HITS      (always with both K4 and K3 paths, see
                                                               THEORY_AUDIT.md G6)
       erdos-137-k6-cn4/src/planted.py check K6LOG            (hard gate, THEORY_AUDIT.md G5)
  3. any block or binomial that verify.py leaves without a witness (THEORY_AUDIT.md G1) is re-certified with
     audit/certify.py (Pocklington primality certificates, re-checked); certificates go to certificates/;
  4. writes results_macros.tex and results.json;
  5. compiles paper.pdf (pdflatex, bibtex, pdflatex x2) and checks: no LaTeX error, no undefined reference
     or citation, no "??", no overfull hbox, no em or en dash in the PDF text or in the sources.

Options:
  --k4 PATH            k4 logs: directory of job logs, or a .tgz containing logs/prod
  --k6 PATH [PATH ...] k6/C(n,4) logs: directories and/or shard tarballs (merged)
  --k3 PATH            k3 hit list (default ../../erdos-137-k3/hits-K132.txt)
  --compile-only       only rebuild and check the PDF with the current macros
  --dry-run            run everything but write macros to results_macros.dryrun.tex and do not compile
Exit status 0 only if every gate passes (for --dry-run: if ingestion and verification ran).
"""
import argparse
import ast
import datetime as dt
import hashlib
import json
import math
import re
import shutil
import subprocess as sp
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent                                   # .../emw-harvest
K4PKG = ROOT / "erdos-137-k4"
K6PKG = ROOT / "erdos-137-k6-cn4"
K3HITS = ROOT.parent / "erdos-137-k3" / "hits-K132.txt"
INGEST = HERE / "ingest"
sys.path.insert(0, str(HERE / "audit"))
import certify  # noqa: E402

PY = sys.executable
K3_CPU_H = 9.5            # erdos-137-k3 record: 34 251 CPU-s
K3_CANDS = 54


ENV = {**__import__("os").environ, "PYTHONDONTWRITEBYTECODE": "1"}   # leave the package directories untouched


def sh(cmd, cwd, out, timeout=3600):
    """Run a verifier, tee its output to `out`, return (returncode, text)."""
    r = sp.run(cmd, cwd=cwd, text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=timeout, env=ENV)
    Path(out).write_text(r.stdout)
    return r.returncode, r.stdout


# ---------------------------------------------------------------- locating and unpacking logs
def is_logdir(p):
    return p.is_dir() and any(f.suffix == ".txt" and f.name != "hits.txt" for f in p.iterdir())


def extract(tgz, dest):
    dest.mkdir(parents=True, exist_ok=True)
    with tarfile.open(tgz) as t:
        t.extractall(dest, filter="data")
    cands = [p for p in dest.rglob("prod") if is_logdir(p)]
    if not cands:
        raise SystemExit(f"{tgz}: no logs/prod directory inside")
    return cands


def merge(dirs, dest):
    """Copy every job log of several shard directories into one directory (names are unique per job)."""
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    for d in dirs:
        for f in d.glob("*.txt"):
            if f.name == "hits.txt":
                continue
            tgt = dest / f.name
            if tgt.exists() and tgt.read_bytes() != f.read_bytes():
                raise SystemExit(f"conflicting logs for job {f.name}")
            shutil.copy2(f, tgt)
    return dest


def resolve(paths, tag, defaults):
    """Return (merged log directory, list of tarballs used, list of source directories)."""
    paths = [Path(p).resolve() for p in paths] if paths else [p.resolve() for p in defaults if p.exists()]
    dirs, tars = [], []
    for p in paths:
        if p.is_file() and p.name.endswith((".tgz", ".tar.gz")):
            tars.append(p)
            dirs += extract(p, INGEST / f"{tag}-{p.stem}")
        elif is_logdir(p):
            dirs.append(p)
        elif p.is_dir() and is_logdir(p / "logs" / "prod"):
            dirs.append(p / "logs" / "prod")
    if not dirs:
        return None, [], []
    if len(dirs) == 1 and not tars:
        return dirs[0], tars, dirs
    return merge(dirs, INGEST / f"{tag}-merged"), tars, dirs


# ---------------------------------------------------------------- statistics from the logs
def job_names(pkg):
    r = sp.run([PY, "src/run.py", "jobs"], cwd=pkg, text=True, stdout=sp.PIPE, stderr=sp.PIPE, check=True, env=ENV)
    return {l.strip() for l in r.stdout.splitlines() if l.strip()}


def log_stats(logdir, expected):
    done, bad, rows, cands = set(), [], 0, set()
    h = hashlib.sha256()
    for f in sorted(logdir.glob("*.txt")):
        if f.name == "hits.txt":
            continue
        data = f.read_bytes()
        h.update(f.name.encode() + b"\0" + hashlib.sha256(data).digest())
        lines = data.decode().splitlines()
        if not lines or not lines[-1].startswith("passed "):
            bad.append(f.name)
            continue
        done.add(f.stem)
        for l in lines:
            if l.startswith("hit "):
                rows += 1
                cands.add(int(re.search(r"\bN=(\d+)", l).group(1)))
    return {"jobs_expected": len(expected), "jobs_done": len(done & expected), "jobs_missing": len(expected - done),
            "unfinished_logs": bad, "unknown_logs": sorted(done - expected)[:5], "hit_rows": rows,
            "candidates": cands, "max_bits": round(math.log2(max(cands)), 1) if cands else None,
            "logs_digest": h.hexdigest()}


def run_logs_cpu(search_dirs):
    """Sum the CPU seconds and take the max wall from 'success' lines of run logs found near the job logs."""
    cpu, wall, n = 0.0, 0.0, 0
    seen = set()
    for d in search_dirs:
        for base in {d, d.parent, d.parent.parent}:
            for f in list(base.glob("prod-run.log")) + list(base.glob("run_shard*.log")):
                if f.resolve() in seen:
                    continue
                seen.add(f.resolve())
                for l in f.read_text(errors="ignore").splitlines():
                    if l.startswith("success "):
                        p = l.split()
                        cpu += float(p[3]); wall = max(wall, float(p[4])); n += 1
    return (cpu / 3600, wall / 3600, n) if n else (None, None, 0)


def sha_of(files):
    return [(f.name, hashlib.sha256(f.read_bytes()).hexdigest()) for f in files]


# ---------------------------------------------------------------- verification
def parse_bad(text):
    m = re.search(r"without a witness: (\[.*\])\s*$", text, re.M)
    return ast.literal_eval(m.group(1)) if m else None


def certify_items(items, tag):
    out_dir = HERE / "certificates"
    out_dir.mkdir(exist_ok=True)
    ok, fail = 0, []
    for it in items:
        if tag == "k4":
            c, m = it
            cert = certify.cert_block(m, 4)
        elif it[0] == "k6":
            _, c, m = it
            cert = certify.cert_block(m, 6)
        else:
            _, c, n = it
            cert = certify.cert_cn4(n)
        good = certify.check_cert(cert)
        name = f"{tag}-{'-'.join(str(x) for x in it)}"[:120] + ".json"
        (out_dir / name).write_text(json.dumps({"item": [str(x) for x in it], "certificate": cert, "checks": good}, indent=1))
        if good:
            ok += 1
        else:
            fail.append(it)
    return ok, fail


def verify_k4(k4dir, expect_rows):
    rc, txt = sh([PY, "verify.py", "all", str(k4dir)], K4PKG, HERE / "logs" / "k4_verify.out")
    stages = all(s in txt for s in ("constants: OK", "classes: OK", "partition: OK"))
    res = {"rc": rc, "passed": rc == 0 and "ALL CHECKS PASSED" in txt, "fallback": 0, "uncertified": []}
    m = re.search(r"hits: (\d+) rows, (\d+) distinct", txt)
    res["verified_rows"] = int(m.group(1)) if m else None
    if res["verified_rows"] != expect_rows:          # the verifier must have read exactly the ingested logs
        res["passed"] = False
        res["error"] = f"verify.py read {res['verified_rows']} hit rows, ingested {expect_rows}"
        return res
    if not res["passed"]:
        bad = parse_bad(txt)
        if bad is None or not stages or "Traceback" in txt.split("without a witness")[0]:
            res["error"] = txt[-1500:]
            return res
        res["fallback"], res["uncertified"] = certify_items(bad, "k4")
        res["passed"] = not res["uncertified"]
    return res


def verify_k6(k6dir, k4dir, k3hits, expect_rows):
    rc, txt = sh([PY, "verify.py", "all", str(k6dir), str(k4dir), str(k3hits)], K6PKG, HERE / "logs" / "k6_verify.out")
    res = {"rc": rc, "passed": rc == 0 and "ALL CHECKS PASSED" in txt, "fallback": 0, "uncertified": []}
    for key, pat in (("new_rows", r"hits: (\d+) new rows"), ("k4_cands", r"hits: (\d+) distinct c from the k4 run"), ("k3_cands", r"hits: (\d+) distinct c from the k3 run"),
                     ("checked", r"hits: (\d+) candidates checked")):
        m = re.search(pat, txt)
        res[key] = int(m.group(1)) if m else None
    if res["k4_cands"] is None or res["k3_cands"] is None or res["new_rows"] != expect_rows:
        res["passed"] = False        # G6 and path safety: both lists examined, and exactly the ingested rows read
        res["error"] = f"k4/k3 lists examined: {res['k4_cands']}, {res['k3_cands']}; rows read {res['new_rows']}, ingested {expect_rows}\n" + txt[-1500:]
        return res
    if not res["passed"]:
        bad = parse_bad(txt)
        stages = all(s in txt for s in ("constants: OK", "classes: OK", "partition: OK"))
        if bad is None or not stages:
            res["error"] = txt[-1500:]
            return res
        res["fallback"], res["uncertified"] = certify_items(bad, "k6")
        res["passed"] = not res["uncertified"]
    rc2, txt2 = sh([PY, "src/planted.py", "check", str(k6dir)], K6PKG, HERE / "logs" / "k6_planted.out")
    m = re.search(r"planted: OK, all (\d+) found", txt2)
    n = re.search(r"^(\d+) planted solutions", txt2, re.M)
    res["planted"] = f"{m.group(1)}/{m.group(1)}" if m else (f"FAILED ({n.group(1)} planted)" if n else "FAILED")
    if not m:
        res["passed"] = False
    return res


# ---------------------------------------------------------------- macros and build
def tex_escape(s):
    return str(s).replace("\\", r"\textbackslash{}").replace("_", r"\_").replace("%", r"\%").replace("#", r"\#").replace("&", r"\&")


def fmt_h(x):
    return "n/a" if x is None else f"{x:.1f}"


def write_macros(vals, path):
    lines = ["% results_macros.tex: GENERATED by populate_results.py on " + vals["_stamp"] + ". Do not edit by hand.",
             r"\newcommand{\Pending}{\textbf{[PENDING COLAB]}}"]
    for k, v in vals.items():
        if k.startswith("_"):
            continue
        lines.append(rf"\newcommand{{\{k}}}{{{v}}}")
    Path(path).write_text("\n".join(lines) + "\n")


def build_and_check():
    problems = []
    for step in (["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"], ["bibtex", "paper"],
                 ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"],
                 ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]):
        r = sp.run(step, cwd=HERE, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        if r.returncode != 0:
            problems.append(f"{step[0]} failed:\n" + r.stdout[-1500:])
            return problems
    log = (HERE / "paper.log").read_text(errors="ignore")
    blg = (HERE / "paper.blg").read_text(errors="ignore")
    if re.search(r"^! ", log, re.M):
        problems.append("LaTeX error in paper.log")
    for pat, what in ((r"undefined", "undefined reference or citation"), (r"Overfull \\hbox", "overfull hbox"),
                      (r"Rerun to get", "unresolved cross references")):
        if re.search(pat, log):
            problems.append(f"{what} ({len(re.findall(pat, log))}x)")
    if "Warning--" in blg or "error message" in blg:
        problems.append("bibtex warning: " + "; ".join(l for l in blg.splitlines() if "Warning" in l or "error" in l))
    txt = sp.run(["pdftotext", "-enc", "UTF-8", "paper.pdf", "-"], cwd=HERE, text=True, stdout=sp.PIPE, check=True).stdout
    if "??" in txt:
        problems.append("'??' in PDF text")
    for ch, name in ((chr(0x2014), "em dash"), (chr(0x2013), "en dash")):
        if ch in txt:
            problems.append(f"{name} in PDF text ({txt.count(ch)}x)")
        for f in list(HERE.glob("*.tex")) + list(HERE.glob("*.bib")) + list(HERE.glob("*.md")) + list(HERE.glob("*.py")) + list((HERE / "audit").glob("*")):
            if f.is_file() and f.suffix in (".tex", ".bib", ".md", ".py", ".json") and ch in f.read_text(errors="ignore"):
                problems.append(f"{name} in {f.relative_to(HERE)}")
    for pat in ("---", "--"):        # TeX ligatures that would print en or em dashes
        for f in list(HERE.glob("*.tex")) + list(HERE.glob("*.bib")):
            if re.search(r"(?<![!<-])" + re.escape(pat) + r"(?![->])", re.sub(r"%.*", "", f.read_text())):
                problems.append(f"'{pat}' ligature in {f.name}")
    pages = re.search(r"Output written on paper.pdf \((\d+) pages", log)
    print(f"build: paper.pdf, {pages.group(1) if pages else '?'} pages")
    return problems


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--k4"); ap.add_argument("--k6", nargs="+"); ap.add_argument("--k3", default=str(K3HITS))
    ap.add_argument("--compile-only", action="store_true"); ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--force-verify", action="store_true", help="testing only: run the verifiers on incomplete logs")
    a = ap.parse_args()
    (HERE / "logs").mkdir(exist_ok=True)
    if a.compile_only:
        probs = build_and_check()
        print("BUILD CHECKS:", "PASS" if not probs else "FAIL\n  " + "\n  ".join(probs))
        return 0 if not probs else 1

    stamp = dt.datetime.now().strftime("%d %b %Y %H:%M")
    k4dir, k4tars, k4src = resolve([a.k4] if a.k4 else None, "k4",
                                   [K4PKG / "logs" / "prod", K4PKG / "prod-logs.tgz"])
    k6dir, k6tars, k6src = resolve(a.k6, "k6", [K6PKG / "logs" / "prod"] + sorted(K6PKG.glob("shard*.tgz")))
    print("k4 logs:", k4dir, "| k6 logs:", k6dir)
    V = {"_stamp": stamp, "ResultsGenerated": f"generated {stamp} by populate\\_results.py"}
    summary = {"stamp": stamp}
    gates = []

    if k4dir:
        st4 = log_stats(k4dir, job_names(K4PKG))
        cpu4, wall4, _ = run_logs_cpu(k4src)
        V.update(KfourJobsDone=f"{st4['jobs_done']} of {st4['jobs_expected']}", KfourCPUh=fmt_h(cpu4), KfourWallh=fmt_h(wall4) + ("" if wall4 is None else " h"),
                 KfourHitRows=st4["hit_rows"], KfourCands=len(st4["candidates"]), KfourMaxBits=st4["max_bits"])
        d = (sha_of(k4tars)[0][1] if k4tars else st4["logs_digest"])
        V.update(KfourShaA=d[:32], KfourShaB=d[32:])
        complete4 = st4["jobs_missing"] == 0 and not st4["unfinished_logs"]
        gates.append(("k4 all jobs finished", complete4))
        v4 = verify_k4(k4dir, st4["hit_rows"]) if (complete4 or a.force_verify) else {"passed": False, "error": "incomplete", "fallback": 0, "uncertified": []}
        V.update(KfourVerify="all checks passed" if v4["passed"] else ("FAILED" if "rc" in v4 else "not run (incomplete)"),
                 KfourFallback=v4["fallback"])
        gates.append(("k4 verify.py all (+ fallback certificates)", v4["passed"]))
        summary["k4"] = {**{k: v for k, v in st4.items() if k != "candidates"}, "verify": v4, "cpu_h": cpu4, "wall_h": wall4}
    else:
        gates.append(("k4 logs found", False))
    if k6dir and k4dir:
        st6 = log_stats(k6dir, job_names(K6PKG))
        cpu6, wall6, nshard = run_logs_cpu(k6src)
        V.update(KsixJobsDone=f"{st6['jobs_done']} of {st6['jobs_expected']}", KsixCPUh=fmt_h(cpu6), KsixWallh=fmt_h(wall6) + ("" if wall6 is None else " h"),
                 KsixHitRows=st6["hit_rows"], KsixCands=len(st6["candidates"]), KsixMaxBits=st6["max_bits"])
        d = hashlib.sha256("".join(s for _, s in sha_of(k6tars)).encode()).hexdigest() if k6tars else st6["logs_digest"]
        V.update(KsixShaA=d[:32], KsixShaB=d[32:])
        complete6 = st6["jobs_missing"] == 0 and not st6["unfinished_logs"]
        gates.append(("k6 all jobs finished", complete6))
        v6 = verify_k6(k6dir, k4dir, Path(a.k3).resolve(), st6["hit_rows"]) if (complete6 or a.force_verify) else {"passed": False, "error": "incomplete", "fallback": 0, "uncertified": []}
        V.update(KsixVerify="all checks passed" if v6["passed"] else ("FAILED" if "rc" in v6 else "not run (incomplete)"),
                 KsixFallback=v6["fallback"], KsixPlanted=v6.get("planted", r"\Pending"),
                 KsixKfourCands=v6.get("k4_cands", r"\Pending"), KsixKthreeCands=v6.get("k3_cands", r"\Pending"))
        gates.append(("k6 verify.py all with K4 and K3 lists (+ fallback) and planted check", v6["passed"]))
        allc = st6["candidates"] | st4["candidates"] | {int(re.search(r"\bN=(\d+)", l).group(1))
                                                        for l in Path(a.k3).read_text().splitlines() if l.startswith("hit ")}
        V["TotalCands"] = len(allc)
        if cpu4 is not None and cpu6 is not None:
            V["TotalCPUh"] = fmt_h(K3_CPU_H + cpu4 + cpu6)
        unc = v4["uncertified"] + v6["uncertified"]
        if complete4 and complete6 and v4["passed"] and v6["passed"]:
            V["FinalHitList"] = "none"
            V["CertStatus"] = f"complete; every gate passed ({stamp})"
            V["CertComplete"] = "1"
        else:
            V["FinalHitList"] = (tex_escape(unc) if unc else r"\Pending")
            V["CertStatus"] = r"\textbf{NOT COMPLETE}: " + tex_escape("; ".join(n for n, g in gates if not g))
        summary["k6"] = {**{k: v for k, v in st6.items() if k != "candidates"}, "verify": v6, "cpu_h": cpu6, "wall_h": wall6}
    else:
        gates.append(("k6 logs found", False))
        V["CertStatus"] = r"\Pending"

    # fill anything not produced with the pending default
    for name in ("CertStatus", "CertComplete", "KfourJobsDone", "KfourCPUh", "KfourWallh", "KfourHitRows", "KfourCands",
                 "KfourMaxBits", "KfourVerify", "KfourFallback", "KfourShaA", "KfourShaB", "KsixJobsDone", "KsixCPUh",
                 "KsixWallh", "KsixHitRows", "KsixCands", "KsixMaxBits", "KsixPlanted", "KsixVerify", "KsixFallback",
                 "KsixKfourCands", "KsixKthreeCands", "KsixShaA", "KsixShaB", "TotalCands", "TotalCPUh", "FinalHitList"):
        V.setdefault(name, "0" if name == "CertComplete" else ("" if name.endswith("ShaB") else r"\Pending"))
        if V[name] is None:
            V[name] = r"\Pending"
    out = HERE / ("results_macros.dryrun.tex" if a.dry_run else "results_macros.tex")
    write_macros(V, out)
    summary["gates"] = gates
    (HERE / ("results.dryrun.json" if a.dry_run else "results.json")).write_text(json.dumps(summary, indent=1, default=str))
    print("macros:", out.name)
    for n, g in gates:
        print(f"  [{'PASS' if g else 'FAIL'}] {n}")
    if a.dry_run:
        return 0
    probs = build_and_check()
    print("BUILD CHECKS:", "PASS" if not probs else "FAIL\n  " + "\n  ".join(probs))
    ok = all(g for _, g in gates) and not probs
    print("RESULT:", "ALL GATES PASSED: paper.pdf is final" if ok else "NOT FINAL (see above)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
