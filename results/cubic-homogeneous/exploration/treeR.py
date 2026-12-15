from pairR import *
@cache
def combine(typ,m1,m2):
 u=types[typ];ans=0
 for i,j in product(bits(m1),bits(m2)):
    a,b=pairs[i];c,d=pairs[j]
    for k,(p,q)in enumerate(pairs):
        if u&bit((p,b,d,q,a,c)):ans|=1<<k
 return ans
base=[(m,m)for a,b in pairs for m in [sum(1<<j for j,(x,y) in enumerate(pairs) if x==a and y!=b)]]
def relabel(p):return [1<<pairs.index((p[x],p[y])) for x,y in pairs]
ps=[relabel(p)for p in permutations(range(4))]
def act(x,p):
 v=0
 for i in bits(x):v|=p[i]
 return v
def match(x,y):return any(y>>rev[j]&1 for j in bits(x))
def canon(x,y):return min((act(x,p),act(y,p))for p in ps)
pool=set(base);seen=[((a,b),0)for a,b in pool]
for ((x,y),d) in seen:
 if d>=3:break
 seeno=set()
 for (f,g),e in list(seen):
    if e>d:continue
    u=combine(4,x,f)
    if not u:continue
    for i in range(4):
        v=combine(i,y,g)
        if any(match(a,u)and not match(b,v)for a,b in base):
            print('BAD',d,e,i,x,y,f,g,u,v);quit()
        if any(u&~a==0 and b&~v==0 for a,b in pool):continue
        for p in ps:
            h=(act(u,p),act(v,p))
            if h not in pool:
                pool.add(h);seen.append((h,d+e+1))
 if len(seen)>2000:break
print(len(seen))
