from functools import lru_cache
from math import gcd

@lru_cache(120000)
def state(l,p,u,r,k0,a):
 # l positive entries p to left. u entries r, k0 entries a, r>a, right
 k=u+k0
 if p<0 or p>k or l*p+u*r+k0*a:return None
 if not u or not k0 or a==r:
  q=-(a if k0 else r)
  return ('two',) if 0<=q<=l else None
 if p==0:return ('direct',) if r<=k0 and a>=-u else None
 if p==k:return ('tot',) if r+l<=k0 and a+l>=-u else None
 for x in sorted({min(u,p),max(0,p-k0)}):
  y=p-x
  if x==0 or y==0:
   h=state(p,l+(r if x else a),u-x,r,k0-y,a)
   if h:return ('left',x,h)
  if u==x or k0==y:
   h=state(k-p,-(r if x<u else a),y,-a-l,x,-r-l)
   if h:return ('right',x,h)
 return None

def okay(l,p,u,r,k,a):
 if not r:
  return True
 return state(l,p,u,r,k,a) or state(k,-a,u,-r,l,-p)

def cases(n,step):
 for l in range(1,n-1):
  for u in range(1,n-l):
   k=n-l-u
   for p in range(n-1,0,-step):
    if p>u+k:continue
    for q in range(n-1,0,-step):
     if q>l+u:continue
     r,w=divmod(k*q-l*p,u)
     if w or not p>r>=0 or step==2 and (r+n)%2!=1:continue
     yield l,p,u,r,k,-q
if __name__=='__main__':
 from sys import argv
 for n in range(3,int(argv[1])+1):
  count=0;bad=0;eg=[]
  for t in cases(n,int(argv[2])):
   count+=1
   if not okay(*t):
    bad+=1
    if len(eg)<4:eg.append(t)
  print(n,count,bad,eg,flush=True)
