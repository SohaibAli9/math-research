from fractions import Fraction as F
from itertools import product, permutations, combinations
from smallk import *
from kcheck import circuits
S=[
(0,(-8,-1,2),24,'02312013110033221003322121100332'),
(0,(-8,-1,4),23,'00330033110222011111222223111322'),
(0,(-7,2,6),19,'01321023122003312003311222003311'),
(0,(-6,-2,3),19,'03102132112233001223300122330011'),
(0,(-6,-1,4),31,'02312013100332212110033211003322'),
(1,(-4,1,-2),11,'03102132001122332233001111223300'),
(0,(-3,2,2),17,'03102132112233002233001112233001'),
(1,(-2,0,1),11,'0312312012032031'),
(0,(-2,0,1),11,'03322110100332211003322131201302')]
def faces(a,path):
 x,y,z=a
 return (x+y,z,-x,-y-z)if path else (x,y,z,-x-y-z)
def trial(w,shifts):
 m=len(w)//4
 for v in range(4):
    a=shifts[v]
    for b in {(-x)%1 for x in a}:
        for i in range(m):
            t={w[m*u+(i+(b+a[u])//1)%m] for u in range(4)if u!=v}
            if len(t)!=2 or w[m*v+i]in t:return False
 return True
def goodwindow(path,vals,sample,w):
 m=len(w)//4
 a=circuits(w,path,*vals)
 allr={F(i,m*d)for v in a for i,j in combinations(v,2)if i!=j for d in [abs(i-j)] for i in range(m*d+1)}
 mid=F(sample,10*m);r=sorted(allr)
 assert mid not in r and trial(w,[[m*mid*i for i in row]for row in a])
 i=sum(t<mid for t in r)
 lo=r[i-1];hi=r[i]
 for t in [lo,hi,(lo+hi)/2]:
    assert trial(w,[[m*t*i for i in row]for row in a])
 return lo,hi
if __name__=='__main__':
 wins=[]
 for h,z,t,w in S:
    a,b=goodwindow(h,z,t,w);wins.append((faces(z,h),a,b))
    print(h,faces(z,h),a,b,'width',b-a,'min',float(1/(b-a)))
 bad=[]
 for line in open(D+'/exsmallmix'):
    p,*xs=map(int,line.split());x=tuple(xs)
    if any((p*b)//1>=-((-p*a)//1) and x==canonical_face([y%p for y in val],p)for val,a,b in wins):continue
    bad.append((p,x))
 print('direct',len(bad),'max n',max(x[0]for x in bad))
 with open(D+'/exdirect','w')as w:
    for p,x in bad:print(p,*x,file=w)
