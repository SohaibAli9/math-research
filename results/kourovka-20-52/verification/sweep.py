#!/usr/bin/env python3
"""Bridge the finite-field rectangles to SKEW.md. Supply sweep.cpp as executable."""
from functools import cache
from math import gcd,isqrt
from pathlib import Path
import subprocess
import sys

from skew_counts import starting,drops,check_pencil
from verify import exact,require

SETTINGS = {6:(2400,15500,450000,4300),7:(4210,43000,500000,2800)}
LEFT = 45*10**15
RIGHT = 9**20


@cache
def rows(L):
    words = Path(__file__).with_name("sweep_words.txt").read_text().splitlines()
    require(len(words)==len(set(words))==738 and all(len(w) in (6,7) for w in words))
    A,B = starting(L)
    answers = []
    for word in words:
        if len(word)!=L:
            continue
        a,b = drops(word)
        require(A-16*a>=B-16*b>0)
        answers.append((word,a,b))
    require(len(answers)==(333 if L==6 else 405))
    return answers


def constants(L):
    A,B = starting(L)
    N = 9**L
    c,lo,hi,F = SETTINGS[L]
    T = A-16*c*N
    z = 8*(B-16*c*N)
    require(T>0 and T%2==1 and hi+8<N-1)
    return T,z,T*lo+z,T*(hi-48)+z


def raw_input(L):
    data = rows(L)
    header = (L,len(data),*starting(L),9**L,*SETTINGS[L])
    return " ".join(map(str,header))+"\n"+"".join(f"{a} {b}\n" for _,a,b in data)


def witness(target):
    """Independent single-target enumeration, with trial division for q."""
    require(LEFT<=target<=RIGHT and target%2==1)
    L = next(k for k in SETTINGS if constants(k)[2]<=target<=constants(k)[3])
    T,z,_,_ = constants(L)
    e = (target-z+T-1)//T
    while e%6!=1 or (T*e+z-target)%16:
        e += 1
    _,lo,hi,F = SETTINGS[L]
    require(lo<=e<=hi)
    center = e
    for delta in ((0,-1,1) if L==6 and center<30000 else (0,)):
        e = center+48*delta
        r = e+8
        M = 9**L-1
        A,B = starting(L)
        for f in range(1,F+1,2):
            if gcd(r,f)!=1 or 9*f>=r:
                continue
            q = 1+f*(r-9*f)
            if any(q%p==0 for p in range(3,isqrt(q)+1,2)):
                continue
            s = r-8*f
            for word,a,b in rows(L):
                D = exact(target-s*(A-16*a)-8*f*(B-16*b),16)
                if s*r<=D<=r*(11*M//8)+s*M-s*r:
                    i = D*pow(r,-1,s)%s
                    j = exact(D-r*i,s)
                    if j>M:
                        h = (j-M+r-1)//r
                        i += h*s
                        j -= h*r
                    require(0<=i<=11*M//8 and 0<=j<=M)
                    a1,b1 = starting(L,i,j)
                    require(target==s*(a1-16*a)+8*f*(b1-16*b))
                    return word,i,j,q,f
    raise ValueError(f"No representation for {target}")


def run():
    check_pencil()
    covered = LEFT
    for L in SETTINGS:
        T,z,a,b = constants(L)
        require(a<=covered<b)
        data = raw_input(L)
        print("PASS length",L,"words",len(rows(L)),"range",a,b,flush=True)
        if len(sys.argv)>1:
            subprocess.run([sys.argv[1]],input=data,text=True,check=True)
        covered = b
    require(covered>=RIGHT)
    for t in (LEFT+1,10**18+3,10**19+7,RIGHT):
        print("PASS sweep witness",t,witness(t))
    if len(sys.argv)>1:
        print("PASS sweep covers",LEFT,"through",RIGHT)


if __name__=="__main__":
    run()
