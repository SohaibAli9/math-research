from math import gcd,isqrt
from fractions import Fraction as F
def hit(x,z,p):
 return p<=6*x<=2*p and 3*p<=6*z<=4*p and 3*(z-x)>=p
def broad(x,z,p):
 return hit(x,z,p) or (p<=7*x<=2*p and 4*p<=7*z<=5*p and 7*(z-x)>=3*p)
def lines(n,rule):
 bad=[]
 for a in range(1,n+1):
    for b in range(-n,n+1):
        if gcd(a,b)>1:continue
        if not any(rule(t*a%5003,t*b%5003,5003)for t in range(5003)): bad.append((a,b))
 return bad
def trial(p,rule,ex):
 d={k for k in range(p)if not any(rule(x,x*k%p,p)for x in range(p))}
 return d-{b*pow(a,-1,p)%p for a,b in ex if a%p}
if __name__=='__main__':
 for test in (hit,broad):
    b=lines(19,test);print('bad',len(b),b)
    for p in range(2,260):
        if not all(p%d for d in range(2,isqrt(p)+1)):continue
        q=trial(p,test,b)
        if q:print(p,len(q),sorted(q)[:6])
