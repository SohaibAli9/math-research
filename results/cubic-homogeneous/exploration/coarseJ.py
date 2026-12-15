from coarseE import *
from math import gcd,lcm
from fractions import Fraction as F
g=exceptions()['J']
chords=[(i+7,(i+2)%7+7)for i in range(7)]+[(6,0)]
n=len(chords)
def q(u,v):return tuple(int((u,v)==e)-int((v,u)==e) for e in chords)
def add(a,b,z=1):return tuple(x+z*y for x,y in zip(a,b))
def normalize(x):
 t=gcd(*x)
 if not t:return tuple(x)
 if next(y for y in x if y)<0:t=-t
 return tuple(y//t for y in x)
def eqn(E):
 S,eq,s,c=E
 v=S[0];h={v:(0,)*n}
 for t in S:
    for x,y,u in eq:
        if y in h:x,y=y,x
        if x not in h:continue
        h[y]=add(h[x],add(q(x,u),q(u,y)))
 a,b,c=[add(q(s,u),h[u],-1)for u in g[s]]
 return tuple(sorted(normalize(add(u,v,-1))for u,v in [(a,b),(b,c),(a,c)]))
def push(basis,z,mod=0):
 v=z
 for q in basis:
    i=next(i for i,x in enumerate(q)if x)
    if v[i]:
        v=[x*q[i]-v[i]*y for x,y in zip(v,q)]
        v=tuple((x%mod)for x in v)if mod else normalize(v)
 if not any(v):return basis
 i=next(i for i,x in enumerate(v)if x)
 d=[]
 for z in basis:
    if z[i]:
        z=[x*v[i]-y*z[i]for x,y in zip(z,v)]
    d.append(tuple(t*pow(next(i for i in z if i),-1,mod)%mod for t in z)if mod else normalize(z))
 d.append(tuple(t*pow(v[i],-1,mod)%mod for t in v)if mod else normalize(v))
 return tuple(sorted(d,key=lambda x:next(i for i,y in enumerate(x) if y)))
def zeros(rows,m=0):
 curr={()}
 for row in rows:
    d=set()
    for B in curr:
        if any(push(B,e,m)==B for e in row):d.add(B)
        else:
            for e in row:
                a=push(B,e,m)
                if len(a)<n:d.add(a)
    curr=d
 return curr
if __name__=='__main__':
 E=list(coarse(g));p=list({eqn(s)for s in E})
 print('templates',len(p),len(set(x for row in p for x in row)));print('forms',p[:3])
 for m in [0,2,3,5,7,11,13,17,19,23,29,101]:
    basis=zeros(p,m);print(m,len(basis),Counter(n-len(B)for B in basis),flush=True)
