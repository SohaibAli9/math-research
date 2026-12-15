from itertools import product
from cactus import X,PAIRS,transition,image
from functools import cache
@cache
def begin(a,b):return sum(1<<j for j,(x,y) in enumerate(PAIRS) if x not in (a,b) and len({a,b,y})==2)
@cache
def end(a,b):return sum(1<<j for j,(x,y) in enumerate(PAIRS) if y not in (a,b) and len({a,b,x})==2)
def legal(m):
 s=begin(*m[:2])
 for x in m[2:-2]:s=image(transition(X[x]),s)
 return s&end(*m[-2:])
def search(n):
 bad=[(0,*w) for w in product(range(3),repeat=n+1) if not legal((0,*w))]
 h={}
 for row in bad+[(1,)*(n+2)]:
    x=row
    for i in range(len(x)):
        if not x[i]:continue
        if i not in h:
            h[i]=tuple(a*x[i]%3 for a in x);break
        x=tuple((a-x[i]*b)%3 for a,b in zip(x,h[i]))
 full=[u for u in product((1,2),repeat=n+2) if all(sum(a*b for a,b in zip(u,t))%3==0 for t in h.values())]
 print(n,'count',len(bad),'rank',len(h),'forms',len(full),full[:2], 'records',bad[:4],flush=True)
if __name__=='__main__':
 for n in range(2,10):search(n)
