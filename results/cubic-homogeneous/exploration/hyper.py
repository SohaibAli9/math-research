from random import Random
from math import prod
from collections import Counter
def solve(d,p,steps=40,repeat=60):
 rng=Random(17017)
 def normalize(t):
    norm=(sum(x**p for x in t)/d)**(1/p)
    return tuple(x/norm for x in t)
 def dual(t):return normalize([x**(1/(p-1))for x in t])
 def pair(a,b):
    if d==3:return [(sum(a)*sum(b)-sum(a[i]*b[(-i-j)%3]for i in range(d)))/6 for j in range(3)]
    if d==2:return [(sum(a)*sum(b)-a[j]*b[j])/3 for j in range(2)]
 vals=Counter();top=0;ans=None
 for _ in range(repeat):
    u,v,w=[normalize([rng.random()**rng.randint(1,7)for j in range(d)])for i in range(3)]
    for j in range(steps):
        u=dual(pair(v,w));v=dual(pair(w,u));w=dual(pair(u,v))
    value=sum(a*b for a,b in zip(u,pair(v,w)))/d
    vals[round(value,9)]+=1
    if value>top:ans=(u,v,w);top=value
 print(d,p,top,vals.most_common(4),ans)
if __name__=='__main__':
 for p in (1.18,1.19,1.2,1.21,1.25,4/3):
    solve(3,p)
