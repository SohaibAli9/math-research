from itertools import permutations
from collections import Counter
def strict(d):
 s=0
 for i,t in enumerate(sorted(d)[:-1]):
  s+=t-i
  if s<=0:return False
 return True
def neighbors(V,hi,lo):
 n=len(V[0])
 t=[2*n-2-sum(p[i] for p in V) for i in range(n)]
 for k,p in enumerate(V):
  q=sorted(range(n),key=p.__getitem__)
  for i,j in zip(q,q[1:]):
   if t[i]==hi and t[j]==lo:yield None;return
   if t[i]==t[j]+1:
    w=list(p);w[i],w[j]=w[j],w[i]
    v=list(V);v[k]=tuple(w);yield tuple(v)
def check(V,hi,lo):
 seen={V};stk=[V]
 while stk:
  v=stk.pop()
  for q in neighbors(v,hi,lo):
   if q is None:return True
   if q not in seen:
    seen.add(q);stk.append(q)
 return False
def all_cases(n):
 P=list(permutations(range(n)))
 full=tuple(range(n))
 inv={p:sum(1<<(i*n+j) for i in range(n) for j in range(i+1,n) if p[i]<p[j]) for p in P}
 stats=Counter()
 for a in P:
  for b in P:
   if inv[a]&inv[b]:continue
   v=(full,a,b)
   d=tuple(2*n-2-i-a[i]-b[i] for i in full)
   S=set(d)
   for lo in S:
    for hi in S:
     if hi<lo+2 or (hi-lo>2 and any(lo<x<hi for x in S)):continue
     adj=list(d)
     adj[d.index(hi)]-=1;adj[d.index(lo)]+=1
     if not strict(adj):continue
     if not check(v,hi,lo):
      print('FAIL',n,v,d,hi,lo);quit()
     stats['pass']+=1
 print(n,stats,flush=True)
if __name__=='__main__':
 for n in range(3,9):all_cases(n)
