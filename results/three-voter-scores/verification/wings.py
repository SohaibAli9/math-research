from functools import lru_cache
from search import sequences
from itertools import permutations
from collections import Counter
@lru_cache(12000)
def choices(A,m):
 ans={}
 def rec(d,pos,p):
  if not d:
   k=tuple(sum(v>i for v in p) for i in range(m))
   ans[k]=p;return
  for i,t in enumerate(d):
   if i and d[i-1]==t:continue
   if pos<=t<=pos+m:
    rec(d[:i]+d[i+1:],pos+1,p+(t-pos,))
 rec(A,0,())
 return ans

@lru_cache(30000)
def match(B,Y):
 if not B:return True
 # unused rank is 0
 for j,v in enumerate(B):
  if j and v==B[j-1]:continue
  if v in Y:
   k=Y.index(v)
   if match(B[:j]+B[j+1:],tuple(i+1 for t,i in enumerate(Y)if t!=k)):return True
 return False

def wings(d):
 n=len(d)
 for m in range(1,n):
  for a in range((n-m)+1):
   c=n-m-a
   A,B,C=d[:a],d[a:a+m],tuple(n-1-x for x in d[::-1][:c])
   if (A and (A[0]>m or A[-1]<a-1)) or (C and (C[0]>m or C[-1]<c-1)):continue
   Ap=choices(A,m)
   if not Ap:continue
   Cp=choices(C,m)
   for u in Ap:
    for v in Cp:
     Y=tuple(sorted(a+i-j for i,j in zip(v,u)))
     if match(B,Y):return a,m,c,Ap[u],Cp[v],Y
 return None
if __name__=='__main__':
 for n in range(2,14):
  count=0;bad=0;example=[]
  for d in sequences(n):
   if any(sum(d[:i])==i*(i-1)//2 for i in range(1,n)):continue
   u=wings(d)
   if u is None:
    bad+=1
    if bad<=4:example.append(d)
   count+=1
  print(n,count,bad,example,flush=True)
  if bad:break
