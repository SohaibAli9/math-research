from itertools import permutations
from three import *
from collections import Counter
def simple(L,R):
 if len(L)==1:
  p,l=L.most_common()[0];M=sorted(R.items(), reverse=True)
  if len(M)==1:M.append((M[0][0]-1,0))
  if len(M)==2:
   (r,u),(a,k)=M
   return state(l,p,u,r,k,a)
 if len(R)==1:
  q,k=R.most_common()[0];M=sorted(L.items())
  if len(M)==1:M.append((M[0][0]+1,0))
  if len(M)==2:
   (r,u),(a,l)=M
   return state(k,-q,u,-r,l,-a)
 return False
def option(l,p,u,r,k,neg):
 n=l+u+k
 for sign in [1,-1]:
  P={sign*p:l,sign*r:u,sign*neg:k}
  for z,w in P.items():
   if z<1:continue
   for g in range(1,min(w,n-z)+1):
    S=P.copy();S[z]-=g
    for v in permutations(S):
     take=z;L=Counter();R=Counter()
     for t in v:
      a=min(take,S[t]);take-=a
      if a and t+g:L[t+g]+=a
      if S[t]-a:R[t]+=S[t]-a
     if simple(L,R):
      return sign,z,g,L,R
 return False

if __name__=='__main__':
 from sys import argv
 for n in range(3,int(argv[1])+1):
  count=0;bad=0;eg=[]
  for t in cases(n,int(argv[2])):
   count+=1
   if not okay(*t) and not option(*t):
    bad+=1
    if len(eg)<4:eg.append(t)
  print(n,count,bad,eg,flush=True)
