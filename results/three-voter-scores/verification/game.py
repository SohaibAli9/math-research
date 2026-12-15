from itertools import permutations
from functools import lru_cache
from math import comb
from sys import argv
from collections import Counter
W=list(permutations(range(3)))

def children(Z, x):
 found=set()
 for i,j,k in W:
  R,Q,V=Z[i],Z[j],Z[k]
  u=x-R[0]-Q[-1]
  if u in V:
   T=tuple(sorted((R[1:],Q[:-1],tuple(r for r in V if r!=u))))
   if T not in found:
    found.add(T)
    yield (i,j,k,R[0],Q[-1],u),T

def initialize(n):
 @lru_cache(120000)
 def win(Z,last):
  m=len(Z[0]);i=n-m
  h=sum((n-1)+x for x in range(i,n))-sum(sum(v) for v in Z)
  if not m:return h==0
  lo=max(i-h,last,0);hi=(comb(n,2)-comb(i,2)-h)//m
  if m==1:lo=hi
  for x in range(lo,hi+1):
   if not any(win(T,x) for _,T in children(Z,x+n-1)):return False
  return True
 return win
def run(n):
 w=initialize(n)
 Z=(tuple(range(n)),)*3
 result=w(Z,0)
 print(n,result,w.cache_info(),flush=True)
 if not result:
  for x in range((n-1)//2+1):
   print(x,[(move,w(T,x)) for move,T in children(Z,x+n-1)])
 w.cache_clear()
 return result
if __name__=='__main__':
 for n in range(2,int(argv[1])+1):
  if not run(n):break
