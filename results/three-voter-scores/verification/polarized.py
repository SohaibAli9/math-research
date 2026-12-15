"""Signed matching counts with two types of odd diagonal."""
from functools import lru_cache
from itertools import combinations
from search import sequences


def coefficient(z, modes=None, unsigned=False):
    """Top exterior coefficient of the selected two-forms.

    None or zero requires one point in each set of n endpoint slots.
    Values 1 and 2 require two slots in the indicated set.
    """
    n = len(z)
    modes = modes or (0,)*n
    choices = []
    for i in sorted(range(n), key=lambda i:min(z[i],2*n-2-z[i])):
        opts = []
        for j in range(max(0,z[i]-n+1),min(n,z[i]+1)):
            k = z[i]-j
            if modes[i] and j>=k:continue
            u, v = (0,n) if not modes[i] else ((0,0) if modes[i] == 1 else (n,n))
            x, y = 1 << (u+j), 1 << (v+k)
            opts.append((x|y, ((y-x) & ~x), (-1)**k if not unsigned else 1))
        choices.append(tuple(opts))
    @lru_cache(maxsize=90000)
    def visit(i, used):
        if i==n:return 1
        total=0
        for both,between,sign in choices[i]:
            if both&used:continue
            v=visit(i+1,used|both)
            if not unsigned and (between&used).bit_count()%2:v=-v
            total+=sign*v
        return total
    answer=visit(0,0)
    visit.cache_clear()
    return answer


def options(z,preferred=False):
    odd=[i for i,t in enumerate(z) if t&1]
    if not odd:
        yield (0,)*len(z)
        return
    if preferred:
        v=[0]*len(z)
        for j,i in enumerate(odd):v[i]=1+j%2
        yield tuple(v)
    for a in combinations(odd[1:],len(odd)//2-1):
        chosen=(odd[0],)+a
        yield tuple(0 if t%2==0 else 1 if i in chosen else 2 for i,t in enumerate(z))


def strict(d):
    t=0
    for j,u in enumerate(d[:-1]):
        t+=u-j
        if t==0:return False
    return True


if __name__=='__main__':
    for n in range(2,13):
        count=ordinary=alt=block=failed=0
        for d in sequences(n):
            if not strict(d):continue
            z=tuple(x+i for i,x in enumerate(d))
            count+=1
            if not coefficient(z):
                ordinary+=1
                if ordinary==1:print('ordinary zero',z,flush=True)
            opts=options(z,True)
            if not coefficient(z,next(opts)):alt+=1
            if not coefficient(z,next(opts)):
                block+=1
                if not any(coefficient(z,s) for s in opts):
                    failed+=1
                    if failed==1:print('polarized zero',z,flush=True)
        print(n,count,ordinary,alt,block,failed,flush=True)
