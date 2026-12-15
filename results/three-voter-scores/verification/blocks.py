from functools import lru_cache
from itertools import permutations
from three import cases
from sys import argv

@lru_cache(None)
def images(k):
 z=set()
 for p in permutations(range(k)):
  t=tuple(sorted(2*i-v for i,v in enumerate(p)))
  if len(set(t))==k:z.add(t)
 return z

@lru_cache(12000)
def opts(n,k,t):
 if k<9:
  return {sum(1<<(i+t) for i in v) for v in images(k) if v[0]+t>=0 and v[-1]+t<n}
 return None

def feasible(l,p,u,r,k,neg):
 n=l+u+k
 groups=[(l,p),(u,l+r),(k,l+u+neg)]
 groups.sort()
 X,Y,W=(opts(n,a,b) for a,b in groups)
 if W is None:
  def check(z):
   g,t=groups[-1];xs=[i-t for i in range(n) if 1<<i&z]
   return min(xs)>=1-g and max(xs)<=2*g-2
 else:check=W.__contains__
 return any(not x&y and check(((1<<n)-1)^x^y) for x in X for y in Y)
if __name__=='__main__':
 for n in range(3,int(argv[1])+1):
  a=b=0;bad=[]
  for t in cases(n,int(argv[2])):
   a+=1
   if not feasible(*t):
    b+=1
    if len(bad)<4:bad.append(t)
  print(n,a,b,bad,flush=True)
