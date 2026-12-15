from motif import *
from cactus import node,covers,transition
@cache
def restriction(c,m):return menu(lambda y,z:y==c and m>>z&1)
def studygen(g,c,h):
 out=[v for v in range(len(g))if v not in h and any(x in h for x in g[v])]
 seen=set();ok={}
 def side(v,p):
    if v not in h:return restriction(colors[v],q[v,p])
    a,b=[t for t in g[v]if t!=p]
    return node(side(a,v),side(b,v))
 co=0
 for colors in outside(g,h):
    co+=1
    for o in product(*(options(g,h,v,colors) for v in out)):
        q={(t,v):k for t,b in zip(out,o) for v,k in b.items()}
        a=IDENTITY
        for v in c:a=append(a,side(next(t for t in g[v]if t not in c),v))
        if a in seen:continue
        seen.add(a)
        if closes(a):raise AssertionError((g,c,colors,q))
        sq=join(a,a);cu=join(a,sq)
        if closes(sq):ok.setdefault(2,(colors,q))
        if closes(cu):ok.setdefault(3,(colors,q))
        if any(sq[i]&cu[i]&(1<<i)for i in range(12)):
            ok.setdefault(4,(colors,q));return ok
 return ok
def supports(g,c):
 todo=[frozenset(c)];seen=set(todo)
 for h in todo:
    yield h
    for v,row in enumerate(g):
        if v not in h and sum(t in h for t in row)==1:
            z=h|{v}
            if z not in seen:
                seen.add(z);todo.append(z)
if __name__=='__main__':
 from collections import Counter
 for name,g in exceptions().items():
    if name in ['F2','F3']:continue
    print(name,flush=True)
    stats=Counter();seen=set()
    for c in cycles(g):
        key=(len(c),tuple(sorted(sum(u in c for u in row)for i,row in enumerate(g)if i not in c)))
        if key in seen:continue
        seen.add(key)
        ok={}
        for h in supports(g,c):
            w=studygen(g,c,h)
            for k,t in w.items():ok.setdefault(k,(h,*t))
            if 4 in ok:break
        print(c,sorted(ok),ok.get(4,''),flush=True)
