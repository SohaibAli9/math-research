from functools import lru_cache
from math import gcd


def witness(p,q,n,h,lev=0):
 X=list(range(n+1));X.pop(h)
 if n*q%(p+q):return None
 full=(1<<n)-1
 choices=[]
 for i,x in enumerate(X):
  opts=[]
  for t in (p,-q):
   for j,a in enumerate(X):
    b=2*x+t-a
    if b not in X:continue
    k=X.index(b)
    if lev==1 and (min(j,k)>=h>i or max(j,k)<h<=i):continue
    if lev==2 and j!=i and k!=i:continue
    opts.append((int(t==p),j,k))
  opts.sort(key=lambda t:(min(abs(t[1]-i),abs(t[2]-i)),max(abs(t[1]-i),abs(t[2]-i))))
  choices.append(opts)
 @lru_cache(12000)
 def visit(i,U,V,need,Z):
  if i==n:return () if need==0 else None
  for pos,j,k in choices[i]:
   if i==0 and j>k:continue
   if not 0<=need-pos<n-i or not U>>j&1 or not V>>k&1:continue
   if k<Z[j]:continue
   F=tuple(max(k+1,v) if a<j else v for a,v in enumerate(Z))
   r=visit(i+1,U^1<<j,V^1<<k,need-pos,F)
   if r is not None:return ((X[j],X[k]),)+r
  return None
 z=visit(0,full,full,n*q//(p+q),(0,)*n)
 visit.cache_clear()
 return z

def show(p,q,n,h):
 V=witness(p,q,n,h)
 if not V:return
 X=list(range(n+1));X.pop(h)
 print('X',X)
 print('a',[x for x,y in V]);print('b',[y for x,y in V])
 print('t',[x+y-2*i for (x,y),i in zip(V,X)])

if __name__=='__main__':
 from sys import argv
 for g in range(2,int(argv[1])+1):
  for p in range(1,g//2+1):
   q=g-p
   good=[]
   for h in range(1,g):
    v=witness(p,q,g,h)
    good.append('.' if v else 'X')
   print(g,p,q,''.join(good),flush=True)
