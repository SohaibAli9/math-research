from verify import graph6
from math import *
from itertools import product,combinations
import os,sys
def sym(g):
 n=len(g);p=[]
 def rec(free):
    v=len(p)
    if v==n:yield tuple(p);return
    for w in free:
        if all((t in g[v])==(j in g[w])for t,j in enumerate(p)):
            p.append(w);yield from rec(free-{w});p.pop()
 yield from rec(set(range(n)))
def primary(n):
 for line in open(os.environ['D']+f'/c{n}.g6'):
    g=graph6(line);A=[sum(1<<j for j in q)for q in g]
    if any(sum((v &~m).bit_count() for i,v in enumerate(A)if m>>i&1)<4 for m in range(1,1<<(n-1)) if 1<m.bit_count()<n-1):continue
    yield g,A,line.strip()
def bounds(n):
 cs=0;ss=0
 for g,a,t in primary(n):
    sy=list(sym(g));au=len(sy)
    alpha=[0]*(1<<n)
    for i in range(1,1<<n):
        b=i&-i
        alpha[i]=max(alpha[i^b],1+alpha[(i^b)&~a[b.bit_length()-1]])
    v=0;z=0
    for i in range(n):
        X=(1<<n)-1-(1<<i);y=X
        while y:
            v+=4**(y.bit_count()-alpha[y])
            z+=4**(y.bit_count()-alpha[y&~a[i]])
            y=(y-1)&X
    cs+=v/au;ss+=z/au
    print(t,au,int(v/au),int(z/au),flush=True)
 print(n,cs,ss)
if __name__=='__main__':bounds(int(sys.argv[1]))
