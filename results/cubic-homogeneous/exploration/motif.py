from reductions import *
from cactus import IDENTITY,transition,menu,append,closes,image
from functools import cache
def cycles(g,induced=True):
 for i in range(len(g)):
    def rec(c):
        for j in g[c[-1]]:
            if j<i or j in c:continue
            if induced and any(t in g[j]for t in c[1:-1]):continue
            if len(c)>=2 and i in g[j]:
                if c[1]<j:yield c+[j]
                if induced:continue
            yield from rec(c+[j])
    yield from rec([i])
def outside(g,c):
 pos=[t for t in range(len(g))if t not in c];colors=[-1]*len(g)
 def rec(i,m):
    if i==len(pos):
        if all(len({colors[y]for y in g[v]})==2 for v in pos if not any(w in c for w in g[v])):
            yield tuple(colors)
        return
    v=pos[i]
    for x in range(min(m+1,4)):
        if all(colors[u]!=x for u in g[v]):
            colors[v]=x;yield from rec(i+1,max(m,x+1));colors[v]=-1
 yield from rec(0,0)
def options(g,c,v,colors):
 ports=[t for t in g[v]if t in c]
 fixed=[colors[t]for t in g[v]if t not in c]
 good=set(w for w in product(set(range(4))-{colors[v]},repeat=len(ports)) if len(set(fixed+list(w)))==2)
 opts=[]
 for qs in product([a for a in range(1,16)if not a&(1<<colors[v])],repeat=len(ports)):
    if all(w in good for w in product(*[[i for i in range(4)if o>>i&1]for o in qs])):
        opts.append(qs)
 return [dict(zip(ports,t))for t in opts if not any(x!=t and all(a&b==a for a,b in zip(t,x))for x in opts)]
@cache
def tr(x,q):
 return menu(lambda y,z:y==x and q>>z&1)
def join(a,b):return tuple(image(b,t)for t in a)
def study(g,c):
 out=[next(x for x in g[v]if x not in c)for v in c]
 done=set();ok={}
 for colors in outside(g,c):
    for o in product(*(options(g,c,v,colors) for v in set(out))):
        q={u:t for x in o for u,t in x.items()}
        a=IDENTITY
        for v,u in zip(c,out):a=append(a,tr(colors[u],q[v]))
        if a in done:continue
        done.add(a)
        if closes(a):raise AssertionError((g,c,colors,q))
        sq=join(a,a);cu=join(a,sq)
        if closes(sq):ok.setdefault(2,(colors,q))
        if closes(cu):ok.setdefault(3,(colors,q))
        if any(sq[i]&cu[i]>>0&(1<<i)for i in range(12)):
            ok.setdefault(4,(colors,q));return ok
 return ok
if __name__=='__main__':
 from collections import Counter
 for name,g in exceptions().items():
    if name in ['F2','F3']:continue
    print(name,flush=True)
    stats=Counter();seen=set()
    for c in cycles(g):
        key=(len(c),tuple(sorted(sum(u in c for u in row)for i,row in enumerate(g)if i not in c)))
        if key in seen:continue
        seen.add(key);w=study(g,c)
        print(c,key,sorted(w),w.get(4,''),flush=True)
