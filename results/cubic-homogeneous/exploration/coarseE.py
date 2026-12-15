from reductions import *
from itertools import product,combinations,permutations
from collections import Counter
def indep(g,s=(),i=0):
    if i==len(g):
        yield s;return
    if not any(x in s for x in g[i]):yield from indep(g,s+(i,),i+1)
    yield from indep(g,s,i+1)
def connected(S,arcs):
 q=[S[0]]
 for i in q:
    for v,w,x in arcs:
        if v==i and w not in q:q.append(w)
        if w==i and v not in q:q.append(v)
 return len(q)==len(S)
def coarse(g):
 for S in indep(g):
    if len(S)<3:continue
    V=list(set(range(len(g)))-set(S))
    r={v:tuple(t for t in g[v]if t in S)for v in V}
    sel=[v for v in V if len(r[v])==3]
    if len(sel)!=1:continue
    eq=[(*r[v],v)for v in V if len(r[v])==2]
    if len(eq)!=len(S)-1 or not connected(S,eq):continue
    colors={v:0 for v in S}
    def rec(k):
        if k==len(V):
            if all(len({colors[w]for w in g[v]})==2 for v in S) and all(len({colors[w]for w in g[v]})==2 for v in V if v!=sel[0]):
                if all(all(colors[w]>1 for w in g[v]if w not in S)for v in V if len(r[v])==2): 
                    if all((len({colors[w]for w in g[v]if w not in S}|{1})==2) for v in V if len(r[v])==1):
                        yield tuple(colors[i]if i not in S else 4 for i in range(len(g)))
            return
        i=V[k]
        for x in ([2,3]if r[i] else range(4)):
            if all(colors.get(w,-1)!=x for w in g[i]):
                colors[i]=x;yield from rec(k+1);del colors[i]
    val=next(rec(0),None)
    if val:yield S,eq,sel[0],val
if __name__=='__main__':
 for name,g in exceptions().items():
    if name in ['F2','F3']:continue
    print(name,flush=True)
    stats=list(coarse(g));print(len(stats),stats[:3],flush=True)
