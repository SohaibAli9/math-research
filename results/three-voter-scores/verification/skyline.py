from functools import lru_cache
from collections import defaultdict,deque
from math import isqrt
from sys import argv

def certify(T,band=None):
 if band is None:band=T+1
 @lru_cache(None)
 def nxt(state,x):
  a,b=state
  def free(t):
   return a.count(-1-t) if t<0 else 2-b.count(t)
  out=[]
  for i in range(-1-max(a,default=-1),x//2+1):
   j=x-i
   if not free(i) or free(j)<1+int(i==j):continue
   p,q=list(a),list(b)
   for t in (i,j):
    if t<0:p.remove(-1-t)
    else:q.append(t)
   p=tuple([0]*(2-q.count(0))+[z+1 for z in p])
   q=tuple(sorted(z-1 for z in q if z))
   if max(p+q,default=-1)<band:out.append((p,q))
  return out

 seq=defaultdict(list)
 queue=deque()
 def admit(h,t,s,w):
  key=h,t
  if not s:
   print('MISS',T,band,h,t,w)
   return False
  if any(k.issubset(s) for k in seq[key]):return True
  seq[key]=[k for k in seq[key] if not s.issubset(k)]+[s]
  queue.append((h,t,s,w))
  return True
 admit(0,0,frozenset({((),())}),())
 trials=0
 while queue:
  h,t,s,w=queue.popleft()
  if s not in seq[h,t]:continue
  for x in range(max(t-1,-h),(isqrt(8*(T-h)+1)-1)//2+1):
   trials+=1
   r=frozenset(y for a in s for y in nxt(a,x))
   if not admit(h+x,x,r,w+(x,)):return
 print(T,band,nxt.cache_info().currsize,trials,sum(map(len,seq.values())),max(map(len,seq.values())),max(len(t) for v in seq.values() for t in v),flush=True)

for x in range(int(argv[1]),int(argv[2])+1):
 certify(x,int(argv[3]) if len(argv)>3 else None)
