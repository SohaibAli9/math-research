from itertools import combinations
from functools import lru_cache

def hints(a,S,h):
 counts=[2]*a+[0]*h
 for k in S:
  counts[k]-=1
  counts[k+h]+=1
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
 h=a+1-a%2
 amount=(a+1)//2
 good={s for s in combinations(range(a),amount) if hints(a,s,h)}
 out=[]
 for u in range(h):
  works=[s for s in good if tuple(sorted((2*a+u-i)%h for i in s)) in good]
  if not works:out.append(u)
 print(a,h,len(good),out,sorted(good)[:4],flush=True)
for a in range(1,13):explore(a)
