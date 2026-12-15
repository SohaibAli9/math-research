from itertools import combinations,combinations_with_replacement
from math import isqrt, comb
from functools import lru_cache

def possibilities(a):
 def rec(d,slack):
  if len(d)==a:yield d,slack;return
  i=len(d)
  for x in range(max(d[-1] if d else 0,i-slack),a+1):
   yield from rec(d+(x,),slack+x-i)
 return rec((),0)

def frontier(a,S,R):
 b=a-R-1
 if b<0:return [0,2] if a==1 else None
 count=[2]*(a-R)+[1]*(2*R)+[0]
 for k in S:
  count[k+b]-=1
  count[k+b+1]+=1
 return tuple(count)

@lru_cache(120000)
def feasible(z,c):
 if not z:return True
 a=next(j for j,v in enumerate(c) if v)
 j=0
 if z[0]<2*a:return False
 for j,u in enumerate(z):
  k=u-a
  if k>=len(c):break
  if c[k]>(a==k):
   ext=list(c);ext[a]-=1;ext[k]-=1
   if feasible(z[:j]+z[j+1:],tuple(ext)):return True
 return False

@lru_cache(None)
def all_masks(T):
 R=isqrt(T);r=2*R+1;w=T-R*R
 return list(combinations(range(r),w))
def successes(d,T):
 a=len(d)
 z=tuple(x+i for i,x in enumerate(d))
 R=isqrt(T)
 return frozenset(S for S in all_masks(T) if feasible(z,frontier(a,S,R)))

if __name__=='__main__':
 worst=1; W={}
 for a in range(2,10):
  count=0;bad=0;small=0
  for d,t in possibilities(a):
   if t<=1:continue
   count+=1
   h=successes(d,t);f=len(h)/len(all_masks(t))
   if f<worst:
    print('WORST',a,d,t,len(h),len(all_masks(t)),flush=True);worst=f;W[t]=d
   if f<=0.5:small+=1
   if not f:
    bad+=1
    if bad<5:print('BAD',a,d,t)
  print(a,count,small,bad,flush=True)
  if bad:break
