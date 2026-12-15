from itertools import permutations,product,combinations
from verify import graph,graph6,palette,properties,valid,edges_of
from collections import Counter
import os,sys
def lift(f,g,h):
 k=len(f)
 return graph(4*k,[(i,k*j+i)for i in range(k)for j in range(1,4)]+[(k+i,2*k+f[i])for i in range(k)]+[(2*k+i,3*k+g[i])for i in range(k)]+[(3*k+i,k+h[i])for i in range(k)])
def space(g):
 edges=edges_of(g);n=len(g);k=n//4;m=len(edges)
 rows=[0]*n
 for j,(u,v)in enumerate(edges):rows[u]|=1<<j;rows[v]|=1<<j
 lead={}
 for b in (1,2):
    val=[-1]*n;val[0]=0;q=[0]
    for v in q:
        for t in g[v]:
            e=tuple(sorted((v,t)));d=(v//k)^(t//k)
            x=val[v]^(1<<edges.index(e)if d&b else 0)
            if val[t]==-1:val[t]=x;q.append(t)
            else:
                r=x^val[t]
                while r:
                    pivot=r&-r
                    if pivot not in lead:lead[pivot]=r;break
                    r^=lead[pivot]
 free=[1<<i for i in range(m)if (1<<i) not in lead]
 gens=[]
 for flag in free:
    y=flag
    for piv in sorted(lead,reverse=True):
        if (lead[piv]&y).bit_count()%2:y|=piv
    gens.append(y)
 def gen(i,p):
    if i==0:yield p
    else:
        yield from gen(i-1,p)
        yield from gen(i-1,p^gens[i-1])
 a=sum(all(0<x&r<r for r in rows)for x in gen(len(gens),0))
 return len(free),a
if __name__=='__main__':
 for k in range(2,int(sys.argv[1])+1):
    stats=Counter()
    for data in product(permutations(range(k)),repeat=3):
        g=lift(*data)
        if not properties(g)['connected']:continue
        d,a=space(g)
        mode=0 if a else 1 if palette(g,3) else 2
        if mode and stats[mode]<3:print('alt',k,mode,d,a,data,flush=True)
        stats[mode]+=1
    print(k,stats,flush=True)
