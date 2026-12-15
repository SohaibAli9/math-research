from math import gcd,isqrt
from itertools import product
from os import environ
D=environ["D"]
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def masks(p,x,margin):
 L=H=A=B=C=0;z=abs(x)*margin
 for j in range(p):
    t=j*x%p
    a=t-z;b=t+z
    u=1<<j
    if a>=0 and 6*b<=p:L|=u
    if 2*a>=p and 3*b<=2*p:H|=u
    if 8*a>=3*p and 2*b<=p:A|=u
    if 2*a>=p and 8*b<=5*p:B|=u
    if 7*a>=3*p and 7*b<=4*p:C|=u
 return L,H,A,B,C
def two(a,b,c,d):
 return (a&b)|(c&d)|((a|b)&(c|d))
def three(a,b,c,d):
 return ((a&b)&(c|d))|((a|b)&(c&d))
def acceptable(K,L,M,N):
 a,b,c,d,e=K
 f,g,h,i,j=L
 k,l,m,n,o=M
 p,q,r,s,t=N
 return (two(a,f,k,p)&(b|g|l|q)) | (two(c,h,m,r)&(d|i|n|s)) | (two(d,i,n,s)&(c|h|m|r)) | three(e,j,o,t)
def run():
 v=361;q=4096
 psmall=[p for p in range(367,q//2)if prime(p)]
 z=(1<<len(psmall))-1
 hit=[sum(1<<j for j,p in enumerate(psmall) if min((p*t)%q,-p*t%q)<=p)for t in range(q)]
 w={i:masks(q,i,1)for i in range(-v,v+1)}
 misses=0;bad=0;maxcount=0
 for line in open(D+'/klinessix'):
    x=tuple(map(int,line.split()))
    pts=acceptable(*(w[i]for i in x))
    if not pts:
        print('absent',x,flush=True);bad+=1;continue
    mask=z;k=0
    while pts and mask:
        mask&=~hit[(pts&-pts).bit_length()-1];k+=1;pts&=pts-1
    maxcount=max(maxcount,k)
    if mask:
        misses+=mask.bit_count()
        if misses<=5: print('miss',x,mask.bit_count(),k,flush=True)
 print(bad,misses,maxcount,flush=True)
if __name__=='__main__':run()
