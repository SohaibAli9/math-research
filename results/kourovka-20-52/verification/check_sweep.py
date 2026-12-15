#!/usr/bin/env python3
"""All 738 short matrices by literal Gaussian elimination, then direct interval union."""
from pathlib import Path
import subprocess
import sys

from chain import coefficients
from skew_counts import matrix
from sweep import rows,starting,constants,SETTINGS,LEFT,RIGHT
from verify import require


def recount(word,binary):
    L = len(word)
    n = 2*L+14
    d = L+4
    params = [n,0,d]
    c = coefficients(L,0,0)
    for k in range(d):
        y = [int(i==k) for i in range(d)]
        a = matrix(y[3:],y[:3],c,word)
        params.extend(t for row in a for t in row)
    raw = subprocess.check_output([binary],text=True,input=" ".join(map(str,params)))
    data = [list(map(int,r.split())) for r in raw.splitlines()]
    require(len(data)==2 and all(len(r)==n+1 for r in data))
    require(sum(map(sum,data))==3**d and not any(x for r in data for x in r[1::2]))
    b,r = [sum(t*3**i for i,t in enumerate(row)) for row in data]
    return b+r,b


def run():
    require(len(sys.argv)==3,"supply recount and check_sweep executables")
    ranker,checker = (str(Path(t).resolve()) for t in sys.argv[1:])
    total = 0
    covered = LEFT
    for L,(c,low,high,F) in SETTINGS.items():
        raw = []
        A,B = starting(L)
        for word,a,b in rows(L):
            p,q = recount(word,ranker)
            require((p,q)==(A-16*a,B-16*b),(word,p,q))
            raw.append((p,q))
            total += 3**(L+4)
        require(raw[0]==(A,B))
        T,z,l,h = constants(L)
        require(T==A-16*c*9**L and z==8*(B-16*c*9**L))
        require(l<=covered<h)
        covered = h
        header = " ".join(map(str,(L,len(raw),T,z,low,high,F)))+"\n"
        print("PASS literal ranks at length",L,"rows",len(raw),flush=True)
        subprocess.run([checker],check=True,text=True,
                       input=header+"".join(f"{p} {q}\n" for p,q in raw))
    require(covered>=RIGHT)
    print("PASS independent sweep with",total,"literal alternating ranks")


if __name__=="__main__":
    run()
