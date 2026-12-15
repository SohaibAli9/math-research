from verify import graph6,properties,palette,edges_of
from reductions import cut_edge
from repair import colours
from subfalls import maximals
from collections import Counter
import os,sys
def systems(g,s):
 S=[i for i in range(len(g))if s>>i&1]
 T=[i for i in range(len(g))if not s>>i&1]
 a=[i for i in T if sum(s>>j&1 for j in g[i])==2]
 b=[i for i in T if sum(s>>j&1 for j in g[i])==3]
 if len(a)+len(b)!=len(T):return
 sr={i:k for k,i in enumerate(S)}
 tr={i:k for k,i in enumerate(T)}
 w={i:sum(1<<tr[j] for j in g[i]) for i in S}
 for i in a:
    w[i]=1<<tr[i]|1<<tr[next(u for u in g[i] if u in tr)]
 ws={i:sum(1<<sr[j] for j in g[i]if j in sr) for i in T}
 right=any(all(0<x&m<m for m in w.values())for x in range(1,1<<len(T),2))
 left=any(all(x&ws[i] in (0,ws[i]) for i in a)and all(0<x&ws[i]<ws[i] for i in b)for x in range(1,1<<len(S),2))
 return left,right,len(a)//2
for n in range(4,int(sys.argv[1])+1,2):
 stats=Counter()
 for line in open(os.environ['D']+'/c%d.g6'%n):
    g=graph6(line)
    if palette(g,3) or not all(properties(cut_edge(g,e))['bridgeless']for e in edges_of(g)):continue
    for s in maximals(g):
        z=systems(g,s)
        if z:
            if not all(z[:2]) and stats[z]<2:print('alt',n,line.strip(),s,z,flush=True)
            stats[z]+=1
 print(n,stats,flush=True)
