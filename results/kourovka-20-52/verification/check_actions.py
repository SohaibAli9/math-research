#!/usr/bin/env python3
"""Check cyclic normal Hall subgroup witnesses at and across the construction changes."""
from math import gcd
from pathlib import Path
import sys

from class_witness import free_scalar,group,recount
from verify import cyclic,direct,frobenius,require,small_counts


def run(rectangles,ranker):
    for a,d in ((7,3),(13,3),(19,9),(49,3),(31,15),(13**3*37**2,3)):
        u = free_scalar(a,d)
        require(pow(u,d,a)==1 and all(gcd(pow(u,j,a)-1,a)==1 for j in range(1,d)))
    for t in (5,7,9,15,21,27):
        g = group(t,cyclic=True)
        a,d,u = g["cyclic_kernel"],g["scalar_order"],g["scalar"]
        x = direct(frobenius(a,d,u),cyclic(g["m"]))
        require(small_counts(x)==(g["order"],t,g["m"]))
    print("PASS six scalar orders and six groups by direct multiplication")
    for t in (55,171,99173328431):
        g = group(t,cyclic=True)
        a,d,u = g["cyclic_kernel"],g["scalar_order"],g["scalar"]
        require(pow(u,d,a)==1 and all(gcd(pow(u,j,a)-1,a)==1 for j in range(1,d)))
        require((d+(a-1)//d)*g["m"]==t)
    print("PASS all nontrivial powers at the prime-search maximum")
    cases = (10**11+1,10**16+1,45*10**15-1,45*10**15+1,9**20,
             2*10**20+1,4*10**21+1,45000300000000000000009,10**24+1,10**26+1)
    count=0
    for t in cases:
        g = group(t,rectangles,True)
        a,d,u = g["cyclic_kernel"],g["scalar_order"],g["scalar"]
        require(pow(u,d,a)==1 and all(gcd(pow(u,j,a)-1,a)==1 for j in range(1,d)))
        count += recount(g,ranker)
    print("PASS",len(cases),"cyclic-kernel witnesses and",count,"matrix ranks")
    for n in (25,26,38,65,112,143,144,200,561,562,1123,39999,40000,40001):
        g = group(9**n+2,rectangles,True)
        a,d,u = g["cyclic_kernel"],g["scalar_order"],g["scalar"]
        require(d==3 and (u*u+u+1)%a==0 and gcd(u-1,a)==1)
        h = g["nilpotent_complement"]
        while h%3==0:
            h //= 3
        require(h==1)
    print("PASS 14 orders with exponent-three complement through 9^40001+2")


if __name__=="__main__":
    require(len(sys.argv)==3,"supply rectangles and recount")
    run(*(str(Path(path).resolve()) for path in sys.argv[1:]))
