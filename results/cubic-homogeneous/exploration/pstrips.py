from itertools import product
from plines import *
from pbox import *
from pathlib import Path
lines0=lines(19,hit)
def add(a,b,t=0):return [b,0,0,0,0,0,a,t*a]
def cycle(a,b,t,n):
 h=add(a,b,t)
 adj=[[]for _ in range(6*n+1)]
 for (u,v),d in zip(edges,h):
    for i in range(n):
        x=6*i+u;y=6*((i+d)%n)+v
        adj[x].append(y);adj[y].append(x)
 for i in range(n):
    adj[6*i+3].append(6*n);adj[6*i+4].append(6*n)
 return adj
def join(a,b,t,m,n):
 adj=cycle(a,b,t,m);q=cycle(a,b,t,n)
 z=list(range(6*m,6*(m+n)+1))
 for d,(u,v)in zip(add(a,b,t),edges):
    if d<0:u,v=v,u;d=-d
    for i in range(d):
        z[6*i+v]=6*i+v
        z[6*(n-1-i)+u]=6*(m-1-i)+u
 rows=[(v,[6*(m+n)if x==m*6 else x for x in r])for v,r in enumerate(adj[:-1])]
 rows+=[(z[v],[z[x]for x in r]) for v,r in enumerate(q[:-1])]
 return rows,z[0:-1]
def search(a,b,t,m,n):
 if n:
    rows,z=join(a,b,t,m,n)
 else:
    rows=list(enumerate(cycle(a,b,t,m)[:-1]));z=[]
 N=(m+n)*6
 inp=[15 if i%6 not in (3,4)else 6 for i in range(N)]+[1];inp[3]=2
 targets=[[]for _ in inp];neigh=[set()for _ in inp]
 for i,row in rows:
    for j,x in enumerate(row):
        targets[x].append((row[j-1],row[j-2]))
        neigh[x].add(i);neigh[i].add(x)
 def rec(vec,q):
    for i in q:
        u=vec[i]; changes=[]
        if u&(u-1)==0:
            changes.extend((x,15^u)for x in neigh[i])
        for x,y in targets[i]:
            for j,k in ((x,y),(y,x)):
                v=vec[k]
                if not v&u:changes.append((j,v|u))
                elif not(v|u)&((v|u)-1):changes.append((j,15^u))
        for x,w in changes:
            if (vec[x]&w)!=vec[x]:
                vec[x]&=w
                if not vec[x]:return None
                q.append(x)
    best=min(((r.bit_count(),-sum(vec[j].bit_count()==1 for j in neigh[i]),i) for i,r in enumerate(vec) if r.bit_count()>1 and targets[i]),default=None)
    if not best:return vec
    i=best[-1];mask=vec[i]
    while mask:
        aux=vec[:];aux[i]=mask&-mask;mask&=mask-1
        val=rec(aux,[i])
        if val:return val
 res=rec(inp,[i for i,w in enumerate(inp)if w!=15])
 if res:
    return ''.join(str(res[j].bit_length()-1)for j in range(6*m)),''.join(str(res[j].bit_length()-1)for j in z)
if __name__=='__main__':
 for t,xx in [(0,lines0),(1,[(1,0),(1,1),(1,-1)])]:
    for a,b in xx:
        for i in range(max(a,abs(b),2),17):
            val=search(a,b,t,i,i+1)
            if val:
                print(t,a,b,i,*val,flush=True)
                break
        else:print('fail',t,a,b,flush=True)
