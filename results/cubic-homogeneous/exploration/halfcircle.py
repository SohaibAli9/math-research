from itertools import product, permutations, combinations
pairs=list(combinations(range(4),2))
def flags():
 colors=[0]
 def rec(mx):
    if len(colors)==8:
        yield tuple(zip(colors[::2],colors[1::2]))
        return
    for v in range(min(mx+2,4)):
        colors.append(v)
        yield from rec(max(mx,v))
        colors.pop()
 yield from rec(0)
def ok(c,bits):
 for v in range(4):
    for k in range(2):
        N=[c[b if v==a else a][k^j]for (a,b),j in zip(pairs,bits) if v in (a,b)]
        if len(set(N))!=2 or c[v][k]in N:return False
 return True
def signworks(c,bits,s):
 for v in range(4):
    for k in range(2):
        N=[(c[b if v==a else a][k^j],c[b if v==a else a][k^j^1],y if v==a else -y)for (a,b),j,y in zip(pairs,bits,s) if v in (a,b)]
        for p in (1,-1):
            for t in product(*[(x,z) if u==p else (x,)for x,z,u in N]):
                if len(set(t))!=2 or c[v][k]in t:return False
 return True
if __name__=='__main__':
 allc=list(flags());print(len(allc))
 for x in product(range(2),repeat=3):
    if not any(x):continue
    bits=(0,0,0)+x
    valid=[c for c in allc if ok(c,bits)]
    print(x,len(valid))
    for signs in product([-1,1],repeat=3):
        q=(0,0,0)+signs
        w=next((c for c in valid if signworks(c,bits,q)),None)
        print(signs,w)
