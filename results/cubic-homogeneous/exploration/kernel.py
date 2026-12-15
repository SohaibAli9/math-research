from itertools import product, permutations, combinations
from math import gcd,sin,cos,pi
def poly(a,T):
 m=len(a)
 v=[sum(x*y for x,y in zip(a[i:],a)) for i in range(m)]+[0,0]
 w=[v[i+1]+v[abs(i-1)]-2*v[i] for i in range(m+1)]
 def f(row):
    x,y,z=map(abs,row)
    if max(x,y,z)>m:return 0
    return T*v[x]*v[y]*v[z]+w[x]*v[y]*v[z]+w[y]*v[x]*v[z]+w[z]*v[x]*v[y]
 return f
def can(v):
 t=tuple(sorted(v));return min(tuple(y-t[0]for y in t),tuple(t[-1]-y for y in t[::-1]))
def t3(v):
 a,b,c,d=v;return a-d,b-d,c-d
def av(v,t,m,f):
 q=t3(v);out=f([0,0,0])
 for x in range(1,m//max(map(abs,q))+1):
    out+=2*f([x*j for j in q])*cos(2*pi*x*sum(i*j for i,j in zip(q,t)))
 return out
def weight(m):
 return [round(50*sin(pi*(i+1)/(m+1)))for i in range(m)]
if __name__=='__main__':
 for m in [8,9,10,11,12]:
    f=poly(weight(m),.381);g=poly(weight(m),.267)
    print(m,weight(m),f((0,0,0)),g((0,0,0)))
 f=poly(weight(8),.381);g=poly(weight(10),.267)
 c={can((*a,0))for a in product(range(-8,9),repeat=3)if gcd(*a)==1}
 bad=[];bad1=[]
 for v in c:
    if any(av(u,[.5]*3,8,f)>0 for u in set(permutations(v))):continue
    bad1.append(v)
    if any(av(u,[1/12,1/12,7/12],10,g)>0 for u in set(permutations(v))):continue
    bad.append(v)
 print(len(c),len(bad1),len(bad));print(sorted(bad1));print(sorted(bad))
