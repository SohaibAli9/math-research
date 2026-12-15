from functools import lru_cache
from collections import defaultdict,deque
from math import isqrt
from sys import argv

def certify(T,band,Nonequiv=0,threshold=1.0,cap=0,check=True):
 b=band
 initial=2*((1<<(2*b))-1)//3

 @lru_cache(maxsize=180000)
 def nxt(state,x):
  out=[]
  for i in range(max(-b,x-b),x//2+1):
   j=x-i
   u=2*(i+b)
   v=2*(j+b)
   if (state>>u)&2 or (state>>v)&2 or u==v and (state>>u)&1:continue
   w=state+(1<<u)+(1<<v)
   if w&3==2:out.append(w>>2)
  return out
 seq=defaultdict(list)
 queue=deque()
 merges=0
 def admit(h,t,s,w):
  nonlocal merges
  key=h,t
  if not s:
   print('MISS',T,band,threshold,cap,h,t,w,len(seq),merges,flush=True)
   return False
  for u in range(-isqrt(2*T),t+1):
   if any(k.issubset(s) for k in seq.get((h,u),[])):return True
  if threshold<1.0 and len(s)>Nonequiv:
   best=None
   for k in seq[key]:
    if len(k)<=Nonequiv:continue
    e=k.intersection(s)
    if len(e)>Nonequiv and len(e)>=min(len(k),len(s))*threshold:
     if best is None or len(e)>len(best):best=e
   if best is not None:
    s=best;merges+=1
  if cap and len(s)>cap:
   s=frozenset(sorted(s)[:cap])
  for u in range(t,isqrt(2*T)+1):
   if (h,u) in seq:
    seq[h,u]=[k for k in seq[h,u] if not s.issubset(k)]
  seq[key].append(s)
  queue.append((h,t,s,(w+(t,))[-30:]))
  return True
 admit(0,0,frozenset({initial}),())
 trials=0
 while queue:
  h,t,s,w=queue.popleft()
  if s not in seq[h,t]:continue
  for x in range(max(t-1,-h),(isqrt(8*(T-h)+1)-1)//2+1):
   trials+=1
   r=frozenset(y for a in s for y in nxt(a,x))
   if not admit(h+x,x,r,w):return
 print('PASS',T,band,Nonequiv,threshold,cap,nxt.cache_info().currsize,trials,sum(map(len,seq.values())),max(map(len,seq.values())),max(len(t) for v in seq.values() for t in v),merges,flush=True)
 return seq
if __name__=='__main__':
 certify(int(argv[1]),int(argv[2]),int(argv[3]),float(argv[4]),int(argv[5]))
