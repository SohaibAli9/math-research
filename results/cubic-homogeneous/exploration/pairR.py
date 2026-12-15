from poles import *
from functools import cache
p=next(x for x,m,g in allp(6)if g.startswith("EUxo"))
du=[dual(x)for x in permset(p)];t,tri=[x for x,m,g in list(allp(6))[:2]]
c=dual(tri)
for r in du:c&=r
R=sum(1<<j for j,v in enumerate(W)if not dual(1<<j)&~c)
types=[tri,*sorted(permset(p)),R,t]
pairs=list(permutations(range(4),2));rev=[pairs.index(t[::-1])for t in pairs]
@cache
def avail(row,x,y):
 f=set()
 a,b=(pairs[i]for i in(x,y))
 for u,v in product(set(range(4))-set(a),set(range(4))-set(b)):
    for i,(p,q)in enumerate(pairs):
        if row&bit((p,u,v,q,a[0],b[0])):f.add(i)
 return f
@cache
def inward(row,x,y):return {rev[i]for i in avail(row,x,y)}
def meets(u,v,p):return bool(avail(u,*p[:2])&inward(v,*p[2:]))
wc=words(4)
P4=[tuple(pairs.index((i,j))for i,j in zip(z,z[4:]))for z in wc]
N4={p:z for p,z in zip(P4,wc)}
valid={p for p in P4 if meets(R,R,p)}
print(len(P4),len(valid))
for i,u in enumerate(types[:4]):
 for j,v in enumerate(types[:4]):
    bad=[p for p in valid if not meets(u,v,p)]
    print(i,j,len(bad),[wt(N4[p])for p in bad[:4]])
for z in [1,2,3]:
 print('keep',z)
 for j,u in enumerate(types[:4]):
    bad=[]
    for r in bits(R):
        m=W[r]
        for free in product(*(set(range(4))-{m[i],m[i+3]} for i in range(z,3))):
            if not any(bit((*m[:z],*ch,*m[3:]))&u for ch in product(*([{m[i+z],b}for i,b in enumerate(free)]))):
                bad.append((m,free))
    print(j,len(bad),bad[:1])
