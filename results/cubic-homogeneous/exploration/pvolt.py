from verify import graph
from reductions import partial
from itertools import product
from collections import Counter
def hole(p,X,Y,Z):
 return graph(6*p,[ (p*i+k,p*j+(k+s)%p) for i,j,s in [(0,1,Z),(0,2,0),(1,2,0),(0,3,X),(1,4,Y),(2,5,0),(3,5,0),(4,5,0)] for k in range(p)])
def labelled(g,p,low=True):
 outside={i:0 for i in range(3*p,5*p)}
 if low:
    h=graph(6*p+2,[(a,b) for a,row in enumerate(g)for b in row if a<b]+[(0,1)] if False else []) 
    for u in product((1,2),repeat=2*p-1):
        col={i:t for i,t in enumerate((1,)+u,3*p)}
        z=partial(g,col,outside)
        if z:return z
 else:return partial(g,{},outside)
def cases(p):
 for i in range(3):
    for t in product(range(p),repeat=2-i):yield (0,)*i+(1,)+t
if __name__=='__main__':
 for p in (2,3,5):
    for x,y,z in cases(p):
        g=hole(p,x,y,z)
        val=labelled(g,p)
        if val is None:print('lowfail',p,x,y,z, bool(labelled(g,p,False)),flush=True)
        else: print('ok',p,x,y,z,''.join(map(str,val[:6*p])),flush=True)
