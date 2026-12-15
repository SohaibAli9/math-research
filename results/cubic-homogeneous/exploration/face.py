from itertools import product, permutations, combinations
from functools import lru_cache
def base(g,p):
 a,b,c,d=sorted(g)
 return a*6<=p and b*6<=p and ((p<=2*c and 3*c<=2*p) or (p<=2*d and 3*d<=2*p))
def sec(g,p):
 for a,b,c,d in permutations(g):
    if 3*a>=p and a*2<=p and 3*b>=p and b*2<=p and ((6*(c+a)% (6*p))<=p):return True
 return False
def orbit(x,p):return min(tuple(sorted(t*k%p for t in x))for k in range(1,p) if k*x[0]%p==1 or 1 in [t*k%p for t in x])
def cases(p):
 seen=set()
 for r,t in product(range(p),repeat=2):
    u=-1-r-t
    if u%p<max(t,r) or r>t:continue
    disp=(1,r,t,u%p)
    q=min(tuple(sorted(x*pow(v,-1,p)%p for x in disp))for v in disp if v)
    if q not in seen:
        seen.add(q);yield q
if __name__=='__main__':
 for p in (5,7,11,13,17,19,23,29,31,37,43,59,73,83,103,127):
    stats=[];allg=0
    for g in cases(p):
        allg+=1
        if not any(base([(x*j)%p for x in g],p)for j in range(1,p)):
            stats.append(g)
    special=[s for s in stats if not any((s[0]+x)%p==0 for x in s[1:])]
    print(p,allg,len(stats),'extra',len(special),special[:10],flush=True)
