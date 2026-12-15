from itertools import permutations
from search import sequences
from three import cases
from functools import lru_cache

def solve(t,cut):
 n=len(t)
 left=set(range(cut));right=set(range(cut,n))
 A=[0]*n;B=[0]*n
 V=set(range(n))
 def rec(S):
  if not S:return (tuple(A),tuple(B))
  best=n+1
  for i in S:
   M=right if i>=cut else left
   Z=[]
   for a in M:
    b=2*i+t[i]-a
    if b not in V:continue
    if all((j>i or A[j]<a or B[j]<b) and (j<i or a<A[j] or b<B[j]) for j in range(n) if j not in S):
     Z.append((a,b))
   if not Z:return None
   if len(Z)<best:
    best=len(Z);i0=i;Q=Z
  i=i0
  M=right if i>=cut else left
  for a,b in Q:
   A[i]=a;B[i]=b
   M.remove(a);V.remove(b)
   if (v:=rec(S-{i})):return v
   M.add(a);V.add(b)
  return None
 return rec(set(range(n)))
if __name__=='__main__':
 from sys import argv
 for n in range(2,int(argv[1])+1):
  cnt=0
  for d in sequences(n):
   t=tuple(2*x-n+1 for x in d[::-1])
   for c in range(1,n):
    if not solve(t,c):print('FAIL',n,t,c,flush=True);exit()
    cnt+=1
  print(n,cnt,flush=True)
