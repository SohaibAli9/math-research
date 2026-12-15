#!/usr/bin/env python3
"""Serial verification entry point. Default checks the two proofs plus supplements.
Use --quick for smoke tests, or --main for just the two proposed answers.
All compiler products go in a temporary directory outside the source tree.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"


def run(*args,receipt=None):
    cmd = [str(x) for x in args]
    print("+"," ".join(cmd),flush=True)
    if receipt is None:
        subprocess.run(cmd,cwd=ROOT,check=True)
    else:
        raw = subprocess.check_output(cmd,cwd=ROOT)
        if raw!=(ROOT/receipt).read_bytes():
            raise ValueError(f"mismatch with {receipt}")
        print("PASS exact match",receipt,flush=True)


def python(name,*args):
    run(sys.executable,"-B","-u",name+".py",*args)


def compile_program(directory,name):
    out = Path(directory)/name
    run(os.environ.get("CXX","g++"),"-std=c++20","-O3","-march=native",
        "-pedantic","-Wall","-Wextra","-Wconversion","-Werror",name+".cpp","-o",out)
    return out


def checks(directory,quick,main):
    python("verify")
    python("replay")
    python("compare")
    recount = compile_program(directory,"recount")
    rectangles = compile_program(directory,"rectangles")
    interval = compile_program(directory,"field_cover")
    sweep = compile_program(directory,"sweep")
    targets = compile_program(directory,"prime_targets")
    python("construct")
    python("check_ranges")
    python("chain")
    python("skew_counts",recount)
    if quick:
        for i,start in enumerate((7540,13340,19810,198000,198000)):
            python("field",rectangles,i,start,start+4)
        python("field_cover",interval,4,5)
        python("sweep")
    else:
        python("field",rectangles)
        python("field_cover",interval)
        python("sweep",sweep)
        for i in range(2):
            run(targets,10**11,i,2,receipt=f"prime_targets_{i}.txt")
    python("check_targets",targets)
    python("check_field",rectangles,recount)
    python("class_witness",5,9,21,10**8+1,9**144)
    python("class_witness","--rectangles",rectangles,"--recount",recount,
           10**11+1,10**12+1,10**13+1,10**14+1,10**15+1,10**16+1,
           45*10**15-1,45*10**15+1,10**18+3,9**20)
    if not main:
        python("check_matrices")
        python("bands")
        python("lower",recount)
        python("all_powers")
        python("check_fibers")
        python("low_multipliers")
        if not quick:
            python("check_bands",recount)
            python("powers",recount)
            python("selector",recount)
            pairs = compile_program(directory,"prime_pairs")
            python("check_pairs",pairs)
            run(pairs,10**10+1,receipt="prime_pairs.txt")
    if quick:
        print("PASS smoke tests only. Full interval and prime checks were skipped.")
    else:
        print("PASS full arithmetic replay", "main claims" if main else "including supplements")


def entry():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--main",action="store_true")
    parser.add_argument("--quick",action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="kourovka-") as directory:
        checks(directory,args.quick,args.main)


if __name__=="__main__":
    entry()
