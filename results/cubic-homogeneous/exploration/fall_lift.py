from itertools import product, permutations
from random import random,seed
from math import *
seed(31)
def ratio(p):
 def inside(i):
    a,b=(j for j in range(3) if j!=i)
    return sum(prod(p[j][a*(1-x)+b*x]for j,x in enumerate(k))for k in list(product(range(2),repeat=3))[1:-1])/6
 return sum(inside(i)**(2/3)for i in range(3))/3
def test(R):
 mx=0
 for t in range(R):
    p=[[random()**(1+random()*3) for j in range(3)] for i in range(3)]
    p=[[3*x/sum(r)for x in r]for r in p]
    v=ratio(p)
    if v>mx:mx=v;q=p
 print(mx,q)
for p in [[(3,0,0),(3,0,0),(0,3,0)],[(1.5,1.5,0)]*3,[(1.5,1.5,0),(1.5,0,1.5),(0,1.5,1.5)],[(1,1,1)]*3,[(3,0,0),(0,3,0),(0,3,0)]]:
 print(p,ratio(p))
test(10000)
