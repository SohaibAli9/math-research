from repair import colours
from verify import graph6,properties,edges_of,palette,valid
from itertools import product
from reductions import cut_edge
from collections import Counter
import os,sys

def structure(g,c):
 # Base labels are the three nonzero elements, with the permutation 1->2->3->1.
 C=[a+1 for a in c]
 n=len(g); seen={};comps=[]
 for a in range(1,4):
    Y=[i for i in range(n)if C[i]!=a]
    for v in Y:
        if (v,a) in seen:continue
        queue=[v];seen[v,a]=len(comps)
        for t in queue:
            for w in g[t]:
                if C[w]!=a and (w,a) not in seen:
                    queue.append(w);seen[w,a]=len(comps)
        comps.append(queue)
 rows=[]
 for v in range(n):
    a=C[v]
    b=next(i for i in range(1,4) if (a+1 if a<3 else 1)==i)
    u=seen[v,b];w=seen[v,6-b-a]
    di=[seen[p,a]for p in g[v]]
    fourth=[C[z] for z in g[v]]
    if len(set(fourth))==1:
        if len(set(di))==1:return None
        rows.append((di,None,None))
    elif len(set(di))>1:
        j=next(z for z in fourth if fourth.count(z)==1)
        # Repeated neighbour label versus singleton base direction.
        ds=a^j
        dr=next(a^v for v in fourth if v!=j)
        first=ds%3+1
        val=int(first==(dr^ds)) # singleton uses shared direction when h=0
        rows.append((di,(u,w),val))
 return C,seen,comps,rows

def test(g,c,exhaustive=False):
 z=structure(g,c)
 if not z:return 'blocked'
 C,seen,comps,rows=z
 for m in range(0,1<<len(comps),2):
    Q=lambda k:m>>k&1
    ok=True
    for ds,p,z in rows:
        a,b,d=map(Q,ds)
        if a==b==d:
            if p is None:ok=False;break
        else:
            if p is not None and Q(p[0])^Q(p[1])^a^b^d!=z:ok=False;break
    if ok or exhaustive:
        def disp(v):
            u=0
            for i in range(1,4):
                if C[v]!=i and Q(seen[v,i]):u^=C[v]^i
            return u
        # The linear functional against direction i is the XOR coefficient along the other.
        b=[C[v]%3+1^disp(v) for v in range(len(g))]
        if ok!=valid(g,b,4):raise Exception(c,m,ok,b,rows)
        if ok:return 'yes'
 return 'no'
if __name__=='__main__':
 for n in range(6,int(sys.argv[1])+1,2):
    stats=Counter()
    for line in open(os.environ['D']+'/c%d.g6'%n):
        g=graph6(line)
        if not properties(g)['bridgeless'] or not all(properties(cut_edge(g,e))['bridgeless']for e in edges_of(g)) or palette(g,3) or not palette(g,4):continue
        results=Counter()
        for c in colours(g):
            t=test(g,c)
            results[t]+=1
            if t=='yes':break
        k='yes' if results['yes'] else ('fail' if results['no']else 'blocked')
        if k!='yes' and stats[k]<5:print('alt',n,line.strip(),k,results,flush=True)
        stats[k]+=1
    print(n,stats,flush=True)
