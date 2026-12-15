from itertools import permutations,combinations,product
from collections import Counter
import sys
def inv(m):
 g=[0]*len(m)
 for i,a in enumerate(m):g[a]=i
 return g
def canon(m):
 n=len(m)
 for a in range(n):
    w=tuple((m[(i+a)%n]-m[a])%n for i in range(n))
    if w<m:return False
    if tuple(-x%n for x in w)<m:return False
    if (0,)+w[:0:-1]<m:return False
    if (0,)+tuple(-x%n for x in w[:0:-1])<m:return False
 return True
def fit(m,inv,r):
 n=len(m)
 x=[-1]*(2*n)
 b=[int(i in r)for i in range(n)]+[int(inv[i] not in r)for i in range(n)]
 g=[((v-1)%n,(v+1)%n,n+m[v])for v in range(n)]+[((v-1)%n+n,(v+1)%n+n,inv[v])for v in range(n)]
 f=[[]for i in range(2*n)]
 rows=[]
 for v in range(2*n):
    a=[w for w in g[v]if b[w]!=b[v]]
    for w in g[v]:
        if w not in a:f[v].append((w,1))
    if len(a)==2:
        i,j=a;f[i].append((j,0));f[j].append((i,0))
    if len(a)==3:
        rows.append(a)
 if []==rows:pass
 k=0
 for i in range(2*n):
    if x[i]>=0:continue
    x[i]=2*k;k+=1;todo=[i]
    for v in todo:
        for w,val in f[v]:
            if x[w]<0:x[w]=x[v]^val;todo.append(w)
            elif x[w]!=x[v]^val:return False
 if not rows:return True
 a=sorted(set(x[i]//2 for t in rows for i in t))
 for c in product(range(2),repeat=len(a)):
    d=dict(zip(a,c))
    if all(len({d[x[v]//2]^(x[v]&1) for v in t})==2 for t in rows):return True
 return False
def run(n):
 hist=Counter()
 for z in permutations(range(1,n)):
    m=(0,)+z
    if not canon(m):continue
    g=inv(m);ok=False
    for i in range(1,n//2+1):
        for r in combinations(range(n),i):
            if fit(m,g,r):
                ok=True;hist[i]+=1;break
        if ok:break
    if not ok:
        if hist[0]<10:print(n,'fail',m,flush=True)
        hist[0]+=1
 print(n,hist,flush=True)
if __name__=='__main__':
 for n in range(3,int(sys.argv[1])+1,2):run(n)
