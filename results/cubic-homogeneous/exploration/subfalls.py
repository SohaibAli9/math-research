from repair import colours
from verify import graph6,properties,edges_of,palette,valid
from itertools import product
from reductions import cut_edge
from collections import Counter
import os,sys

def maximals(g):
 n=len(g);m=[sum(1<<j for j in row) for row in g]
 def rec(s,free):
    if any((1<<v|m[v])&(s|free)==0 for v in range(n)):return
    if not free:yield s;return
    b=free&-free;free^=b
    yield from rec(s|b,free&~m[b.bit_length()-1])
    yield from rec(s,free)
 yield from rec(0,(1<<n)-1)
if __name__=='__main__':
 for n in range(6,int(sys.argv[1])+1,2):
    k=bad=0
    for line in open(os.environ['D']+'/c%d.g6'%n):
        g=graph6(line)
        if palette(g,3):continue
        k+=1
        pending=set(maximals(g))
        for c in colours(g):
            b=sum(1<<v for v in range(n)if len({c[j]for j in g[v]})<2)
            pending={s for s in pending if s&b}
            if not pending:break
        if pending:
            if bad<5: print(n,line.strip(),len(pending),sorted(v for v in range(n) if min(pending)>>v&1),flush=True)
            bad+=1
    print(n,k,bad,flush=True)
