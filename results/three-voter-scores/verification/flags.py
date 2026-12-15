from functools import lru_cache

@lru_cache(12000)
def possibilities(l,k,p,q,n):
 if not (0<=n<=l+k and l*p-k*q+n==0):return set()
 if n==0 or n==l+k:
  if n:p,q=p+1,q-1
  return {(int(n>0),)*(l+k)} if 0<=p<=k and 0<=q<=l else set()
 W=set()
 for e in (0,1):
  a=p+e
  if 0<=a<=k and l and k:
   W.update((e,)*l+w for w in possibilities(a,k-a,l-q,q,n-e*l))
  a=q-e
  if 0<=a<=l and l and k:
   W.update(tuple(1-z for z in reversed(w))+(e,)*k for w in possibilities(a,l-a,k-p-1,p+1,l-(n-e*k)))
 return W

def cases(h,g,q):
 for x in range(h+1):
  r=h*q-g*x
  if 0<=r<=h:
   V=possibilities(x,h-x,g-q,q,r)
   print(x,r,len(V))
   for w in sorted(V):print(''.join(map(str,w)))

if __name__=="__main__":
 for z in [(25,15,5),(26,18,5),(27,21,4),(30,18,5),(35,21,11)]:
  print(*z);cases(*z)
