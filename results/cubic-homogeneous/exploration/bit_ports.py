from itertools import product,combinations,permutations
from poles import *
def succeeds(w,px,py):
 return any(p in px and q in py and all(p[i] not in {w[i],w[i+3]} and len({*q[i],w[i]})==2 for i in range(3)) for p in px for q in py)
def dualbin(xs,yys):
 val=0
 for j,w in enumerate(W):
    for p in permutations(range(4)):
        xlab=[[p[c]for c in t] for t in xs]
        ylab=[[tuple(p[c+2] for c in y)for y in t]for t in yys]
        if any(all(r[i] not in {w[i],w[i+3]}for i in range(3))for r in xlab) and any(all(len({*r[i],w[i]})==2 for i in range(3))for r in ylab):
            val|=1<<j;break
 return val
def bybits(xoptions,yoptions):
 from itertools import product
 xs=[w for w in product(range(2),repeat=3) if w in xoptions or tuple(1-i for i in w) in xoptions]
 ys=[w for w in product([(0,0),(0,1),(1,1)],repeat=3)if tuple(int(a==b)for a,b in w)in yoptions]
 return dualbin(xs,ys)
if __name__=='__main__':
 full=set(product(range(2),repeat=3))
 for xx in (full,full-{(0,0,0),(1,1,1)}, {(0,0,1),(0,1,0)}, {(0,0,1)}, {(0,0,0)}):
    for yy in (full,{(1,1,1)}, {(0,0,0)}, {(1,1,0),(1,0,1),(0,1,1)}, {(1,0,0),(0,1,0),(0,0,1)}):
        d=bybits(xx,yy);print(len(xx),len(yy),d.bit_count(),names(U^d)[:190])
