"""Explore path families outside a tree through three marked positions."""
from itertools import combinations


def simple(g, x, y, avoid=frozenset()):
    def dfs(v, p):
        if v==y:
            yield p
            return
        for z in g[v][1]:
            if z not in p and z not in avoid:
                yield from dfs(z,p+(z,))
    yield from dfs(x,(x,))


def trees(g,caps):
    seen={}
    for i,j in combinations(caps,2):
        if min(caps[i],caps[j])>4 or max(caps[i],caps[j])>5: continue
        for t in caps:
            if t==i or t==j or caps[t]>4:continue
            for p in simple(g,i,j):
                for mid in range(1,len(p)-1):
                    if t in p and p[mid]!=t:continue
                    for branch in simple(g,t,p[mid],set(p)-{p[mid]}):
                        vertices=frozenset(p+branch)
                        for x in p[:mid]:
                            for y in p[mid+1:]:
                                u,v=sorted((x,y))
                                removed=vertices-{u,v}
                                old=seen.setdefault((u,v),set())
                                if any(s<=removed for s in old):continue
                                old.add(removed)
                                yield u,v,removed,p,branch


def example():
    a=[-1,0,0,0,0,1,1,0]
    rows=[(0,1,1),(0,2,1),(1,2,0),(0,4,0),(1,5,-1),(2,6,-1),
          (3,4,0),(3,5,-1),(3,6,-1),(7,4,0),(7,5,-1),(7,6,-1),(3,7,-1)]
    g=[(v,{}) for v in a]
    for i,j,e in rows:g[i][1][j]=g[j][1][i]=e
    caps={i:4 for i in [3,4,5,6,7]}
    def value(p):
        return sum(a[i] for i in p)+sum(g[i][1][j] for i,j in zip(p,p[1:]))
    n=0
    for i,j in combinations(caps,2):
        print(i,j,sorted({value(p) for p in simple(g,i,j)}))
    for x,y,z,p,b in trees(g,caps):
        n+=1
        vals={value(r):r for r in simple(g,x,y,z)}
        if len(vals)>=3:
            print("found",x,y,z,p,b,vals)
            return
    print("none",n)


if __name__=="__main__":
    example()
