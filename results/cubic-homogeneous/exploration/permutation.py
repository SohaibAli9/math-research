from itertools import permutations
from collections import Counter
import sys
def good(m):
 n=len(m)
 return [i for i in range(n)if ((m[(i+1)%n]-m[i])%n)%2!=((m[i]-m[i-1])%n)%2]
def inv(m):
 g=[0]*len(m)
 for i,a in enumerate(m):g[a]=i
 return g
def canon(m):
 n=len(m)
 for a in range(n):
    w=tuple((m[(i+a)%n]-m[a])%n for i in range(n))
    if w<m:return False
    if tuple(-x%n for x in w)<m:return False
    if (0,)+w[:0:-1]<m:return False
    if (0,)+tuple(-x%n for x in w[:0:-1])<m:return False
 return True
def run(n):
 hist=Counter()
 for z in permutations(range(1,n)):
    m=(0,)+z
    vals=good(m);invv=good(inv(m));k=len(set(m[i]for i in vals)&set(invv))
    if k or not canon(m):continue
    s=tuple(sorted((len(vals),len(invv))))
    if hist[s]<=1:print(n,s,m)
    hist[s]+=1
 print(n,hist,flush=True)
for n in range(3,int(sys.argv[1])+1,2):run(n)
