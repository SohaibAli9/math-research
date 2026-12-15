from halfcircle import *
def transforms():
 for t in combinations(range(6),3):
    q=[0];perm=[None]*4;perm[0]=[0]*3
    for v in q:
        for i in t:
            if v not in pairs[i]:continue
            u=sum(pairs[i])-v
            if u in q:continue
            q.append(u);perm[u]=[perm[v][k]+int(i==3+k)*(1 if v<u else -1)for k in range(3)]
    if len(q)==4:
        yield [tuple(int(i==3+k)+perm[v][k]-perm[u][k]for k in range(3)) for i,(v,u) in enumerate(pairs)]
def apply(t,p):return tuple(sum(x*y for x,y in zip(c,p))for c in t)
if __name__=='__main__':
 allc=list(flags());print(len(allc))
 for x in product(range(2),repeat=3):
    if not any(x):continue
    for t in transforms():
        data=apply(t,x)
        bits=tuple(i%2 for i in data)
        q=tuple(int(any(k))for k in t)
        valid=[c for c in allc if ok(c,bits)]
        m=[tuple(k*z for k,z in zip(q,signs)) for signs in product([-1,1],repeat=6)]
        info=[(s,c)for s in set(m)for c in valid if signworks(c,bits,s)]
        if info:print(x,q,bits,len(info),info[0])
