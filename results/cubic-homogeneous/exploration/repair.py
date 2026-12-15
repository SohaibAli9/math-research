from verify import graph6,properties,edges_of,palette,valid
from reductions import cut_edge
from functools import lru_cache
from collections import Counter
import os,sys
def colours(g):
 n=len(g)
 c=[-1]*n
 def rec(added,left):
    if not left:
        yield tuple(c);return
    blocked,v=max((sum(c[t]>=0 for t in g[i]),i) for i in range(n)if c[i]<0)
    for x in range(min(added+1,3)):
        if all(c[t]!=x for t in g[v]):
            c[v]=x
            yield from rec(max(added,x+1),left-1)
            c[v]=-1
 yield from rec(0,n)
def fix(g,c):
 n=len(g)
 m=[sum(1<<t for t in row) for row in g]
 defects=tuple(b for i,b in enumerate(m)if len({c[t]for t in g[i]})==1)
 if not defects:return 0,0
 singleton=[b for row in g if len({c[t] for t in row})==2 for b in [next(t for t in row if sum(c[t]==c[u]for u in row)==1)]]
 twin={i:0 for i in range(n)}
 for i,row in enumerate(g):
    for t in row:
        if sum(c[t]==c[u]for u in row)==2:twin[i]|=1<<t
 @lru_cache(None)
 def solve(s):
    bans=sum(1<<i for i in range(n) if m[i]&s)
    target=None
    for b in defects:
        if not b&s:
            q=b&~bans
            if not q:return None
            if target is None or q.bit_count()<target.bit_count():target=q
    for i,b in enumerate(m):
        z=b&s
        if z==b:return None
        if z and not(z&(z-1)) and z&twin[i]:
            q=b&~s&~bans
            if not q:return None
            if target is None or q.bit_count()<target.bit_count():target=q
    if target is None:
        assert valid(g,tuple(3 if s>>i&1 else x for i,x in enumerate(c)),4)
        return s
    while target:
        b=target&-target;target^=b
        y=solve(s|b)
        if y is not None:return y
    return None
 return len(defects),solve(0)
if __name__=='__main__':
 for n in range(6,int(sys.argv[1])+1,2):
    hist=Counter()
    for line in open(os.environ['D']+'/c%d.g6'%n):
        g=graph6(line)
        if not all(properties(cut_edge(g,e))['bridgeless']for e in edges_of(g)) or not palette(g,4):continue
        dd=[(fix(g,c),c)for c in colours(g)]
        m=min(t[0]for t,c in dd);d=[(t,c)for t,c in dd if t[0]==m]
        k='min_ok' if all(t[1]!=None for t,c in d) else ('one' if any(t[1]!=None for t,c in d) else 'bad')
        if k!='min_ok' and hist[k]<2:print('alt',n,line.strip(),m,k,d[:4],flush=True)
        hist[k]+=1
        hist['all']+=int(all(t[1]!=None for t,c in dd))
        hist['graphs']+=1
    print(n,hist,flush=True)
