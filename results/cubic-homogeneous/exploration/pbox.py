from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict
from os import environ
D=environ["D"]
edges=[(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,5),(4,5)]
def gauge(mask,X,Y,Z):
 q=[0];k=[None]*6;k[0]=0;W=[Z,0,0,0,0,0,X,Y]
 for v in q:
    for i,(a,b)in enumerate(edges):
        if mask>>i&1:continue
        if a==v and k[b]is None:k[b]=k[a]+W[i];q.append(b)
        if b==v and k[a]is None:k[a]=k[b]-W[i];q.append(a)
 return [f+k[a]-k[b] for (a,b),f in zip(edges,W)]
def works(w,mask,X,Y,Z):
 m=len(w)//6
 M=gauge(mask,F(X),F(Y),F(Z))
 for v in range(6):
    q=[(b if a==v else a,t if a==v else -t)for (a,b),t in zip(edges,M)if v in (a,b)]
    for frac in {0}|{(-t)%1 for x,t in q}:
        for i in range(m):
            c=w[m*v+i]
            z={w[m*b+(i+(t+frac)//1)%m] for b,t in q}
            if v in (3,4):
                if c not in '12':return False
                z.add('0')
            if c in z or len(z)!=2:return False
 return True
if __name__=='__main__':
 for l in open(D+'/pplaned'):
    t,m,k,x,z,w=l.split();t,m,k,x,z=map(int,[t,m,k,x,z])
    X,Z=x//20,z//20
    print(t,m,k,[(a,b)for a in [0,1]for b in [0,1]if works(w,k,X+a,t*(X+a),Z+b)],gauge(k,10,t*10,1),w)
