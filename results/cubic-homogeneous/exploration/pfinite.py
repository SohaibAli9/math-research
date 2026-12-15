from fractions import Fraction as F
from math import gcd,isqrt
from plines import hit
from pstrips import search
from os import environ
D=environ["D"]
def index(z,p):
 return tuple(x*pow(next(u for u in z if u%p),-1,p)%p for x in z)
words={}
for l in open(D+'/pstripwords'):
 h,a,b,m,c,d=l.split();h,a,b,m=map(int,(h,a,b,m))
 words[a,h*a,b]=m
def tasks():
 for p in range(2,512):
    if not all(p%x for x in range(2,isqrt(p)+1)):continue
    for z in range(p):
        if any(hit(x,z*x%p,p)for x in range(1,p)):continue
        if any(k[1]==0 and k[0]%p!=0 and index(k,p)==(1,0,z) and p>=m*(m-1) for k,m in words.items()):continue
        yield p,(1,0,z)
    if p==7:
        for y in range(2,7):
            for z in range(7):
                yield p,(1,y,z)
if __name__=='__main__':
 ts=list(tasks());print(len(ts),ts[-5:],max(p for p,t in ts))
 with open(D+'/pindices','w')as w:
    for p,(x,y,z) in ts:print(p,x,y,z,file=w)
