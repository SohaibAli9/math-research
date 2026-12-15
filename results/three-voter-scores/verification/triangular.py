from itertools import combinations
from functools import lru_cache
from math import isqrt

def hit(a,S,R):
 b=a-R-1
 counts=[2]*(a-R)+[1]*(2*R)+[0]
 if b<0:return True
 for k in S:
  counts[k+b]-=1
  counts[k+b+1]+=1
 def rec(z):
  if z<a:return True
  for x in range(z//2+1):
   y=z-x
   if x>=len(counts) or y>=len(counts) or not counts[x] or counts[y]<1+(x==y):continue
   counts[x]-=1;counts[y]-=1
   if rec(z-1):return True
   counts[x]+=1;counts[y]+=1
  return False
 return rec(2*a-1)
def explore(a):
 t=a*(a+1)//2;R=isqrt(t);c=t-R*R;h=2*R+1
 good=set()
 fail=[]
 for S in combinations(range(h),c):
  if hit(a,S,R):good.add(S)
  else:fail.append(S)
 out=[]
 for u in range(h):
  works=any(tuple(sorted((u-i)%h for i in s)) in good for s in good)
  if not works:out.append(u)
 print(a,R,c,len(good),len(fail),out,fail[:2],flush=True)

for a in range(2,14):explore(a)
