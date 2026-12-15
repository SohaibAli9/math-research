from coarseJ import *
def dirs(B):
 piv=[next(i for i,y in enumerate(x) if y)for x in B]
 for i in range(n):
    if i in piv:continue
    s=[F(0)]*n;s[i]=F(1)
    for r,j in zip(B,piv):s[j]=-r[i]*F(1,r[j])
    m=lcm(*(x.denominator for x in s))
    yield normalize([int(x*m)for x in s])
def solve():
 p=list({eqn(s)for s in coarse(g)})
 bases=sorted(zeros(p))
 return [B for B in bases if not any(B!=A and len(A)<len(B) and all(push(B,r)==B for r in A)for A in bases)]
if __name__=='__main__':
 for i,B in enumerate(solve()):print(i,*dirs(B))
