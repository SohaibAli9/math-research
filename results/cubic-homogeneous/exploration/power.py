from math import comb
from collections import Counter
import sys
def indices(n):
 return [(j,k) for k in range(n+1)for j in range(n-k+1)]
def multinom(n,j,k):
 return comb(n,j)*comb(n-j,k)
def compute(order):
 i28=indices(6)
 M=Counter()
 for z in range(3):
    R=Counter({(0,0,0,0):1})
    for level in range(6):
        S=Counter()
        for (u,v,r,s),c in R.items():
            for i in range(3):
                for j in range(3):
                    if (i+order*j-z)%3:S[u+(i==0),v+(i==1),r+(j==0),s+(j==1)]+=c
        R=S
    M+=R
 return [[M[a+b]for b in i28]for a in i28]
def row(t,r,n=30,alpha=1,beta=1):
 return [comb(5*u,t)*comb(5*(u+v)-t,r)if t<=5*u else 0 for u,v in indices(6)]+[sum(multinom(5,u,v)*comb(6*u,t)*comb(6*(u+v)-t,r)for u,v in indices(5) if t<=6*u)]
def mul(x,y):
 return sum(a*b for a,b in zip(x,y))
def main(o):
 M=compute(o);ind=indices(30)
 A=[row(t,r) for t,r in ind]
 B=[[sum(w*z for w,z in zip(k,x)) for k in M]for x in A]
 bad=Counter(); neg=[];zero=[]
 for i,p in enumerate(ind):
    for j,q in enumerate(ind[:i+1]):
        val=64*A[i][-1]*A[j][-1]-27*mul(B[i],A[j])
        if val<0:
            neg.append((p,q));bad[sum(p)+sum(q)]+=1
        if val==0:zero.append((p,q))
 print(o,len(neg),bad,neg[:8],len(zero),zero[:5],flush=True)
if __name__=='__main__':
 main(1);main(-1)
